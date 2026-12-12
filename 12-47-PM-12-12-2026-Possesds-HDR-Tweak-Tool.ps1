#requires -RunAsAdministrator
# v94 Store/resume hardening follow-up:
# - Microsoft Store companion apps are optional, bounded, silent and non-blocking.
# - Store GUIs (including Realtek Audio Control, NVIDIA Control Panel and MyASUS) are never launched.
# - NVIDIA Control Panel is detected by its actual NVIDIACorp.NVIDIAControlPanel AppX identity.
# - A Store exit code of 0 without AppX registration is not claimed as installed; the optional app is skipped and the driver/OEM sequence continues.
# - Optional Store failures are not retried on every -Resume invocation once checkpointed as SkippedOptionalStore.
# - v94.7 recognizes ATI/AMD Radeon graphics by product name and PCI vendor ID, then stages the official driver package before serial installation.
# - v94.9 reapplies the maximum Windows power plan after driver installation, disables Windows 11 Dynamic Refresh Rate when supported, and selects only a Windows-enumerated primary-display mode. Intel pixel resolution is preserved.
# - v94.10 makes the full LAV Filters component set mandatory, archives and locally installs the MVC add-on, preserves Splitter format selections, and reapplies the requested settings.
# - v94.11 stages Free-Codecs' current LAV 0.83.0-20 nightly, updates older LAV installs, and selects the preferred D3D11 graphics adapter through LAV's settings interface.
# - v94.13 archives and installs current Free-Codecs madVR/MPCVR/OpenCodec packages, then applies the requested PotPlayer x64 video preferences.
# - v94.14 archives the media packages in the initial global PnP download phase, sets each Speakers endpoint to its highest exposed shared format, and applies the requested PotPlayer Audio page settings.
# - v94.15 broadens official system-OEM source routing and states the true best-effort coverage limits for regional/model-selection portals.
# - v94.16 resolves LAV Filters from the current Free-Codecs listing, fixes the stale 404 nightly URL that blocked all installation, and adds -Overwrite for safe in-place installer replay without an uninstall command.
# - v94.17 fixes logged renderer, LAV adapter fallback, Sound/PotPlayer automation, and PowerShell 5.1 display-mode failures; unavailable Intel IPF is a deferred optional dependency.
# - v94.18 pins LAV core/MVC payloads to stable universal AppCache identities and reuses offline LAV files before checking Free-Codecs; PotPlayer category navigation now supports non-TreeItem accessibility providers, and madVR failures include their actual cause.
# - v94.20 extracts ZIP-form madVR payloads even when Free-Codecs names them .exe, broadens PotPlayer/Sound accessibility detection, and reports cached-package replay requirements accurately.
# - v94.23 renames the device mode to -uPNPDevicesInstall, checkpoints its exact package queue and install hashes in ProgramData, uses verified INF installs, skips same/newer installed versions, and restarts/resumes after every five successful package installs.
# - v94.23 checkpoint repair initializes and migrates queue fingerprint/marker properties before they are assigned, allowing a download-complete run to save its queue and continue to installation.
# - v94.24 PnP -Force normalizes saved queue wrappers and replays eligible offline packages once per force run. It bypasses prior cache/ledger skips, allows exact-version repair where the live device match is provable, and preserves completion across reboot resume. Unknown EXEs without a verified silent/no-restart mode remain archived.
# - v94.25 preserves Microsoft Store connectivity while suppressing automatic Windows Update; archives GIMP, Firefox, and PotPlayer Store payloads even when already installed.
# - -ApplyTweaks selects the full Windows/app/media/display/power workflow. Exactly one explicit run mode is required.
# - -uPNPDevicesInstall performs PnP inventory, archives matched device packages, and runs supported unattended installers. It skips Windows/app/media/settings work and resumes from a ProgramData checkpoint after five successful installs and an automatic reboot.

[CmdletBinding()]
param(
    [switch]$Resume,
    [switch]$Reset,
    [switch]$Overwrite,
    [switch]$Force,
    [switch]$ApplyTweaks,
    [switch]$uPNPDevicesInstall,
    [switch]$EnableDiagnosticReport,
    [switch]$NoDiagnosticReport
)

# v92 SINGLE-INSTANCE GUARD:
# A global named mutex prevents a second scheduled-task, Startup-batch, or manual
# invocation from running concurrently. The first process owns the mutex until it exits.
$script:ResumeInstanceMutex = $null
$script:UnattendedRestartViolation = $false
$script:UnattendedRebootPending = $false
$script:OverwriteExisting = [bool]$Overwrite
$script:ForceOfflineInstall = [bool]$Force
$script:PnPForceRunId = ''
$script:ApplyTweaks = [bool]$ApplyTweaks
$script:UPnPDevicesInstall = [bool]$uPNPDevicesInstall
$script:SelectedRunMode = ''
if($script:ApplyTweaks -and $script:UPnPDevicesInstall){Write-Host 'Choose one run mode: -ApplyTweaks or -uPNPDevicesInstall. No work was started.' -ForegroundColor Red;exit 93}
if(-not $script:ApplyTweaks -and -not $script:UPnPDevicesInstall){Write-Host 'No run mode selected. Choose -ApplyTweaks or -uPNPDevicesInstall. No work was started.' -ForegroundColor Yellow;exit 94}
if($script:UPnPDevicesInstall -and $Reset){Write-Host '-Reset cannot be combined with -uPNPDevicesInstall; no installer state or tasks were changed.' -ForegroundColor Red;exit 92}
if($script:ForceOfflineInstall -and -not $script:UPnPDevicesInstall){Write-Host '-Force is reserved for -uPNPDevicesInstall so it cannot replay the full Windows/app/settings workflow. No work was started.' -ForegroundColor Red;exit 91}
if($script:ApplyTweaks){$script:SelectedRunMode='ApplyTweaks'}else{$script:SelectedRunMode='uPNPDevicesInstall'}
$script:LavFiltersStageFailed = $false
$script:MediaPlaybackStageFailed = $false
try {
    $script:ResumeInstanceMutex = New-Object System.Threading.Mutex($false, 'Global\ROG-G635LW-Phreak-Helper-SingleInstance')
    try {
        $script:ResumeInstanceAcquired = $script:ResumeInstanceMutex.WaitOne(0)
    } catch [System.Threading.AbandonedMutexException] {
        $script:ResumeInstanceAcquired = $true
    }
    if (-not $script:ResumeInstanceAcquired) {
        Write-Host '[v94] Another Phreak-Helper instance is already running. This duplicate invocation will exit without touching the checkpoint.' -ForegroundColor Yellow
        exit 0
    }
} catch {
    Write-Host "[v94] Could not acquire the single-instance mutex: $($_.Exception.Message). Exiting safely to avoid a duplicate run." -ForegroundColor Red
    exit 90
}

# Phreak-Helper - Windows 11 OEM Driver & Update Policy Helper v94.25
# Windows 11 best-effort hardware coverage: no make/model allowlist. Official OEM source routes exist for mapped manufacturers; portal access, regional catalogs, direct package discovery, and model-specific support vary. Unknown manufacturers still use detected component-vendor routes where available. The G635LW catalog is optional and never controls installer access.
# v92: Enforces a machine-wide single-instance mutex, removes legacy per-user Startup batch
# launchers and duplicate legacy resume tasks, and keeps one elevated interactive logon task
# that directly starts this script with -Resume -ApplyTweaks. Existing v91 state/archive paths are preserved.
# v89: Fixes Windows PowerShell 5.1 .NET collection conversion in Intel VPU resume reconciliation.
#
# v94.8 unattended execution policy: MSI packages use /qn /norestart REBOOT=ReallySuppress;
# only package-specific EXE modes with a documented quiet and no-restart combination are
# launched. Unknown installers remain in the offline archive. Exit 3010 records a deferred
# restart; exit 1641 is a restart-suppression violation that blocks later installer launches.
# Full -ApplyTweaks mode keeps automatic restarts suppressed. -uPNPDevicesInstall saves its
# exact offline queue and resume task before restarting after each five successful installs.
# Intel IPF dependent XTU work is deferred until a later Windows boot because Intel requires a
# restart for the framework to become active.
# v94.9 does not write private GPU Control Panel settings. Vendor-only DSR/VSR, G-Sync,
# frame caps, anti-aliasing, anisotropic filtering, output gamut, and global GPU preference
# are reported as unsupported by this universal routine; only driver-enumerated modes apply.
#
# v30 changes (cumulative):
# - Fixes resume-state schema compatibility: older JSON rows without LocalPath/other fields are normalized before property assignment.
# - Prevents the terminating "The property LocalPath cannot be found" error seen when resuming packages from older installer state.
# - Keeps the existing Desktop archive location; the Desktop path itself is valid, including when Desktop is OneDrive-backed.
# - Adds explicit local-path diagnostics before package launch and verifies the installer path is a real local filesystem path.
# - Retains the unlimited PnP rescan, serial driver-before-companion dependency ordering, live download speed/percentage output, -Reset, and terminal hold-open behavior.
# - File downloads always emit live percentage, transferred size, elapsed time and MB/s to the terminal.
# - PnPUtil /scan-devices has NO timeout and is allowed to run until Windows reports completion; it is invoked exactly once at the start of each script invocation.
# - PnP rescan output explicitly states that it is local hardware enumeration and performs no download.
# - Direct vendor file downloads use the same progress engine instead of Invoke-WebRequest -OutFile.
# - STAGES 01-05 perform validation/preparation only.
# - STAGE 06 detects the complete present PnP hardware set first.
# - STAGE 07 performs the downloaded-content installation workflow AFTER detection.
# - MyASUS is installed/updated immediately before the final Armoury Crate/Aura stage.
# - v33 performs exactly ONE unbounded PnP device rescan at the start of each script invocation.
# - v35 adds resilient ASUS catalog/network retry handling and a narrowly scoped WinGet Microsoft Store certificate-pinning retry for 0x8A15005E on fresh Windows 11 25H2 installations.
# - v36 repairs/re-registers the existing Microsoft Store package for the interactive administrator before any Microsoft Store companion install, because a fresh Windows 11 image can have the Store package staged but not registered for the current user.
# - v41 does not remove/reinstall Microsoft Store or alter DNS; it only repairs Store registration when the current user is not already registered. If the Store package is absent entirely, it records that condition and continues without treating the Store as a driver failure.
# - v42 forces Microsoft Store companion installs into non-interactive mode and applies a hard WinGet timeout so "Starting package install..." cannot block the ASUS package phase indefinitely.
# - v94.6 adds universal PotPlayer/Web Media Store payloads, LAV Filters, OpenCodec's selected FFmpeg/MVC components, and the WinGet FFmpeg package to the global archive-first sequence.
# - v94.7 classifies ATI Radeon and AMD Radeon packages against live VEN_1002 hardware and stages AMD's official graphics installer through the global archive-first sequence.
# - v94.8 applies a fail-closed unattended installer policy, no-restart handling, and manual/deferred restart checkpoints.
# - v94.10 installs all supported LAV Splitter/Audio/Video architectures and the H.264 MVC add-on from the offline archive, then applies documented settings without resetting Splitter formats.
# - The certificate-pinning bypass is temporary for the Store operation only and is restored immediately afterward.
# - MyASUS and ASUS Microsoft Store companion packages use the same Store retry helper.
# - v33 captures exactly ONE authoritative hardware/driver/software baseline after that rescan.
# - No later phase re-runs PnPUtil /scan-devices or rebuilds the hardware/driver/software inventories.
# - The baseline captured at STAGE 06 is the only hardware-ID, driver-version and software-version list used for the run.
# - After a manual Windows restart, resume continues from the saved post-detection installation checkpoint rather than repeating pre-detection work.
# - The ASUS G635LW catalog is an optional source when that exact system is detected.
# - Other Windows 11 systems use best-effort mapped OEM/component driver and hardware-associated utility discovery.
# - v94.4 recognizes GIGABYTE/GIGA-BYTE systems and checks its official Consumer Download Center followed by the general support portal; package execution is gated by model, signer, or INF hardware-ID matching.
# - v94.5 recognizes Micro-Star International/MSI systems and checks MSI's official Support/Download portal with model, signer, or INF hardware-ID matching.
# - Model-specific packages are selected only after the detected system/device is matched.
# - BIOS/firmware packages are deliberately excluded from unattended execution.
# - v83 resolves XTU from the official ASUS Driver Store first (G635LW, then compatible current Intel-platform ASUS catalogs), rejects legacy ASUS XTU builds, and only falls back to Intel's official XTU when ASUS exposes no current compatible package. XTU runs only when an approved unattended/no-restart installer entry point is present.
# - v14 explicitly prioritizes the ASUS Intel Graphics package for the Core Ultra 9 275HX before all other Intel platform packages and before Intel XTU.
# - v16 retains ALL architecture variants and orders them x64 -> ARM64 -> x86 -> neutral/unspecified.
# - The ASUS platform bundle includes chipset, processor power management (PPM), Serial IO, DTT, CSME/ME, VPU, PMT, GNA and Intel SST components when present in the G635LW catalog.
# - No generic Intel CPU package is allowed to overwrite ASUS OEM platform packages merely to make XTU appear; Windows supplies the processor-class driver and ASUS platform packages remain authoritative.

$ErrorActionPreference = 'Continue'
$ProgressPreference = 'Continue'
$script:MicrosoftStorePrepared = $false

# v59 fatal-runtime diagnostics. If a true terminating PowerShell exception occurs,
# preserve its exact line/command/type in the active log before the existing hold-open
# handler takes over.
trap {
    try {
        $fatal=$_.Exception
        $inv=$_.InvocationInfo
        $line=''
        try { $line=$inv.Line.Trim() } catch {}
        $msg="FATAL SCRIPT ERROR | Line=$($inv.ScriptLineNumber) | Offset=$($inv.OffsetInLine) | Command=$line | Exception=$($fatal.GetType().FullName): $($fatal.Message)"
        if($script:LogFile){ Add-Content -LiteralPath $script:LogFile -Value ("[$(Get-Date -Format 'HH:mm:ss')] [FATAL] $msg") -Encoding UTF8 }
    } catch {}
    break
}

# v36 intentionally keeps the terminal open at the end of manual/interactive runs.
# It also keeps the complete PnP rescan unbounded: Windows is allowed to finish the scan.
# Scheduled -Resume startup runs do not wait for keyboard input.

$Version = 'v94.25'
# Full mode retains force-reconciliation. PnP device-only mode uses the captured
# installed-driver/software inventory as a same/newer-version protection gate.
$script:ForceReconcile = -not $script:UPnPDevicesInstall
$script:ContentCatalogSchema = if($script:UPnPDevicesInstall){'v94.23-pnp-device-install'}else{'v94.23'}
$Base = [System.IO.Path]::Combine([Environment]::GetFolderPath('CommonApplicationData'),'ROG-G635LW-Installer-v91')
$LogDir = [System.IO.Path]::Combine($Base,'Logs')
$StateFile = [System.IO.Path]::Combine($Base,'state.json')
$script:PnPInstallCheckpointFile = [System.IO.Path]::Combine($Base,'PnP-Device-Install-Checkpoint.json')
$ReportFile = [System.IO.Path]::Combine($Base,'Final-Report.txt')
$StableScript = [System.IO.Path]::Combine($Base,'Win11-ASUS-Phreak-Helper.ps1')
$TaskName = 'ROG-G635LW-Installer-v91-Resume'
$script:ReportGatewayUrl = 'https://phreak-helper-reports.possesd.workers.dev/'
$script:ReportScriptFileName = 'Win11-Phreak-Helper-v94.ps1'
$script:DiagnosticConsentUserSid = [Security.Principal.WindowsIdentity]::GetCurrent().User.Value -replace '[^A-Za-z0-9-]','_'
$script:DiagnosticReportConsentFile = [System.IO.Path]::Combine($Base,('Diagnostic-Report-Consented-{0}.flag' -f $script:DiagnosticConsentUserSid))
$script:DiagnosticReportOptOutFile = [System.IO.Path]::Combine($Base,('Diagnostic-Report-Disabled-{0}.flag' -f $script:DiagnosticConsentUserSid))
$script:DiagnosticReportAttempted = $false
$script:DiagnosticReportAttemptedStages = @{}
$script:DiagnosticReportingEnabled = $false
$script:NoDiagnosticReportRequested = [bool]$NoDiagnosticReport
$script:CurrentLiveDevices = @()
$script:CurrentInstalledDrivers = @()
$script:CurrentOSInfo = $null
$script:CurrentBiosInfo = $null
$script:CurrentModel = ''
$script:CurrentRebootCount = 0
$script:CurrentUpdatePass = 0
$script:PnPInstallCheckpoint = $null
$script:PnPInstallBatchRebootRequired = $false
$script:PnPInstallCheckpointWriteFailure = $false
$script:PnPInstallFailures = New-Object System.Collections.Generic.List[object]
$MaxPackagesBetweenReboots = 5

New-Item -ItemType Directory -Force -Path $Base,$LogDir | Out-Null

# v94 FOLLOW-UP: seven-invocation execution cycle.
# This is deliberately evaluated immediately after the machine-wide state directory
# exists and after the single-instance mutex has been acquired. A duplicate process
# cannot consume a counter slot. The counter tracks script process invocations,
# including automatic -Resume invocations after reboot; it does not track package count.
$script:ExecutionCounterFile = [System.IO.Path]::Combine($Base,'Execution-Counter.txt')
$script:ExecutionCounterPrevious = 0
if($script:UPnPDevicesInstall){
    Write-Host '[v94] -uPNPDevicesInstall selected; the seven-invocation counter and reset cycle are untouched.' -ForegroundColor Cyan
}else{
try {
    if (Test-Path -LiteralPath $script:ExecutionCounterFile) {
        $counterText = (Get-Content -LiteralPath $script:ExecutionCounterFile -Raw -ErrorAction Stop).Trim()
        $parsedCounter = 0
        if ([int]::TryParse($counterText,[ref]$parsedCounter) -and $parsedCounter -ge 0 -and $parsedCounter -le 6) {
            $script:ExecutionCounterPrevious = $parsedCounter
        } else {
            Write-Host "[v94] Execution counter is invalid ('$counterText'); safely restarting the seven-run cycle at zero." -ForegroundColor Yellow
        }
    }

    if ($Reset) {
        # An explicitly requested reset also resets the seven-invocation counter.
        Set-Content -LiteralPath $script:ExecutionCounterFile -Value '0' -Encoding ASCII -ErrorAction Stop
        $Resume = $false
        Write-Host '[v94] Explicit -Reset selected; execution counter reset to 0.' -ForegroundColor Yellow
    } else {
        $nextExecution = $script:ExecutionCounterPrevious + 1
        if ($nextExecution -ge 7) {
            # Invocation 7 is the automatic reset pass. Invoke-InstallerReset below
            # clears the existing installer checkpoint/state and preserves the archive.
            Set-Content -LiteralPath $script:ExecutionCounterFile -Value '0' -Encoding ASCII -ErrorAction Stop
            $Resume = $false
            $Reset = $true
            Write-Host '[v94] Execution 7 of 7: automatically selecting -Reset. Installer state will be reset; the offline package archive and installed software/drivers are preserved.' -ForegroundColor Yellow
        } else {
            Set-Content -LiteralPath $script:ExecutionCounterFile -Value ([string]$nextExecution) -Encoding ASCII -ErrorAction Stop
            if ($nextExecution -eq 1) {
                $Resume = $false
                $Reset = $false
                Write-Host '[v94] Execution 1 of 7: normal first-run mode (no switch).' -ForegroundColor Cyan
            } else {
                $Resume = $true
                $Reset = $false
                Write-Host "[v94] Execution $nextExecution of 7: automatically selecting -Resume." -ForegroundColor Cyan
            }
        }
    }
} catch {
    Write-Host "[v94] Could not safely read/update the execution counter at $($script:ExecutionCounterFile). Stopping to avoid running with an unknown cycle state. $($_.Exception.Message)" -ForegroundColor Red
    exit 91
}
}
# Keep one console log in ProgramData so the original run and every elevated -Resume
# invocation append to the same file, even though the resume task runs a stable script copy.
$script:V90ScriptLocation = $PSScriptRoot
if([string]::IsNullOrWhiteSpace($script:V90ScriptLocation)){$script:V90ScriptLocation = (Get-Location).Path}
$script:LogFile = [System.IO.Path]::Combine([string]$LogDir,'powershellv94.log')
$LogFile = $script:LogFile
$script:DiagnosticReportingEnabled = $true
$script:NoDiagnosticReportRequested = $false
if($script:UPnPDevicesInstall){
    $script:DiagnosticReportingEnabled = $false
    $script:NoDiagnosticReportRequested = $true
    Write-Host '-uPNPDevicesInstall disables diagnostic HTTP reports; device details and serial numbers remain in the local run log only.' -ForegroundColor Cyan
}else{
try { Remove-Item -LiteralPath $script:DiagnosticReportOptOutFile -Force -ErrorAction SilentlyContinue } catch {}
try { Set-Content -LiteralPath $script:DiagnosticReportConsentFile -Value 'Diagnostic reporting is enabled by the operator for every v94 invocation.' -Encoding ASCII -ErrorAction Stop } catch { Write-Host "[WARN] Could not persist diagnostic-report state: $($_.Exception.Message)" -ForegroundColor Yellow }
if($NoDiagnosticReport){
    Write-Host 'v94 reporting policy: -NoDiagnosticReport is ignored. Each invocation sends a post-download report before installation and a later checkpoint report when the reporting gateway is reachable.' -ForegroundColor Yellow
} elseif(-not $Resume){
    Write-Host ''
    Write-Host 'Diagnostic email reporting is automatically enabled for this run; -EnableDiagnosticReport is no longer required.' -ForegroundColor Yellow
    Write-Host 'After downloads and before installation, it sends the computer name, model, serial number, downloaded-file list, detected PnP devices, and cumulative AppCache log. Later checkpoint reports carry the updated log.' -ForegroundColor Yellow
    Write-Host ''
}
}
$previousScriptLog = [System.IO.Path]::Combine([string]$script:V90ScriptLocation,'powershellv93.log')
try {
    if((Test-Path -LiteralPath $previousScriptLog) -and -not (Test-Path -LiteralPath $script:LogFile) -and ([System.IO.Path]::GetFullPath($previousScriptLog) -ne [System.IO.Path]::GetFullPath($script:LogFile))){
        Copy-Item -LiteralPath $previousScriptLog -Destination $script:LogFile -ErrorAction Stop
    }
} catch { Write-Host "[WARN] Could not migrate the previous console log: $($_.Exception.Message)" -ForegroundColor Yellow }
$script:DownloadAllContentMode = $false
$script:AllContentDownloadMarker = $null
$script:V90TranscriptStarted = $false
# v84 FIX: do not use Start-Transcript against the same log file that the installer may already be using.
# This avoids the file-lock collision that previously caused Add-Content to fail when a prior
# v91 console still held powershellv91.log open. Write-Log owns the persistent text log.
try {
    Add-Content -LiteralPath $script:LogFile -Value "`r`n===== Phreak Helper v94 START $(Get-Date -Format 'yyyy-MM-dd HH:mm:ss') =====" -Encoding UTF8 -ErrorAction Stop
    Add-Content -LiteralPath $script:LogFile -Value "[INFO] v94 persistent PowerShell log: $script:LogFile" -Encoding UTF8 -ErrorAction Stop
} catch {
    Write-Host "[WARN] Could not initialize powershellv94.log: $($_.Exception.Message)" -ForegroundColor Yellow
}
$TargetUser = [Environment]::UserName
$TargetUserPrincipal = [Security.Principal.WindowsIdentity]::GetCurrent().Name
$TargetUserRoot = [Environment]::GetFolderPath('UserProfile')
$DesktopPath = [Environment]::GetFolderPath('Desktop')
if([string]::IsNullOrWhiteSpace($DesktopPath)){$DesktopPath=[System.IO.Path]::Combine($TargetUserRoot,'Desktop')}
$LegacyLoginResumeBatch = [System.IO.Path]::Combine($TargetUserRoot,'AppData\Roaming\Microsoft\Windows\Start Menu\Programs\Startup','ROG-G635LW-Installer-v91-Resume.bat')
if(-not $script:UPnPDevicesInstall){try { if(Test-Path -LiteralPath $LegacyLoginResumeBatch){Remove-Item -LiteralPath $LegacyLoginResumeBatch -Force -ErrorAction SilentlyContinue} } catch {}}
$LegacyV80ResumeBatch=[System.IO.Path]::Combine($TargetUserRoot,'AppData\Roaming\Microsoft\Windows\Start Menu\Programs\Startup','ROG-G635LW-Installer-v80-Resume.bat')
if(-not $script:UPnPDevicesInstall){try { if(Test-Path -LiteralPath $LegacyV80ResumeBatch){Remove-Item -LiteralPath $LegacyV80ResumeBatch -Force -ErrorAction SilentlyContinue} } catch {}}
$MasterDownloadRoot = [System.IO.Path]::Combine($DesktopPath,'possesds-One-Click-Win-Install')
$DesktopDownloadRoot = $MasterDownloadRoot
$DownloadRoot = $MasterDownloadRoot
$script:AppCacheRoot = [System.IO.Path]::Combine([string]$DownloadRoot,'AppCache')
$script:DiagnosticArchiveLogFile = [System.IO.Path]::Combine($script:AppCacheRoot,'DiagnosticReport-Console-Log.txt')
try {
    New-Item -ItemType Directory -Force -Path $script:AppCacheRoot -ErrorAction Stop | Out-Null
    if(Test-Path -LiteralPath $script:LogFile -PathType Leaf){Copy-Item -LiteralPath $script:LogFile -Destination $script:DiagnosticArchiveLogFile -Force -ErrorAction Stop}
} catch {
    Write-Host "[WARN] Could not initialize the AppCache diagnostic log copy: $($_.Exception.Message)" -ForegroundColor Yellow
}
# v83 startup path initialization deliberately uses System.IO.Path::Combine for the initial paths.
# This prevents Join-Path from entering its interactive ChildPath prompt before MAIN starts.
# The visible archive remains under the user's Desktop as requested. The script never assumes
# that the Desktop path itself is a special object; it is treated as an ordinary filesystem path.
# If OneDrive Files On-Demand marks a downloaded installer online-only, the installer is deferred
# until the file is physically available locally.

function Get-NvidiaBroadcastSdkPackageSet {
    # Select NVIDIA Broadcast SDK redistributables for the detected GPU generation.
    # NVIDIA publishes separate official redistributables for RTX 20/30/40/50 families.
    # Do not fall back to RTX 50 packages when the GPU family cannot be determined.
    $gpuNames = @()
    try {
        $gpuNames = @(Get-CimInstance -ClassName Win32_VideoController -ErrorAction Stop |
            Where-Object { ([string]$_.Name -match '(?i)NVIDIA|GeForce|Quadro|TITAN') -and ([string]$_.Name -match '(?i)RTX|TITAN') } |
            ForEach-Object { [string]$_.Name })
    } catch {
        Write-Log "NVIDIA Broadcast SDK selection could not query Win32_VideoController: $($_.Exception.Message)" 'WARN'
    }
    $gpuText = [string]::Join(' | ', [string[]]$gpuNames)
    $generation = $null
    if ($gpuText -match '(?i)RTX\s*50\d{2}|GeForce RTX 50|Blackwell') { $generation = '50' }
    elseif ($gpuText -match '(?i)RTX\s*40\d{2}|GeForce RTX 40|RTX .*Ada|Ada Generation') { $generation = '40' }
    elseif ($gpuText -match '(?i)RTX\s*30\d{2}|GeForce RTX 30|RTX .*Ampere|Ampere Generation|RTX A\d{4}') { $generation = '30' }
    elseif ($gpuText -match '(?i)RTX\s*20\d{2}|GeForce RTX 20|Quadro RTX|TITAN RTX') { $generation = '20' }

    if (-not $generation) {
        Write-Log "Could not reliably identify the NVIDIA RTX generation from detected adapter name(s): '$gpuText'. NVIDIA AR/Audio/Video SDK downloads are being skipped rather than downloading a mismatched generation." 'WARN'
        return @()
    }
    Write-Log "Detected NVIDIA adapter(s): $gpuText. Selecting official NVIDIA Broadcast SDK redistributables for RTX $generation Series." 'OK'

    $resourceUrl = 'https://www.nvidia.com/en-gb/geforce/broadcasting/broadcast-sdk/resources/'
    try {
        $html = [string](Invoke-WebRequest -Uri $resourceUrl -UseBasicParsing -TimeoutSec 60 -Headers @{'User-Agent'='Mozilla/5.0 (Windows NT 10.0; Win64; x64) ROG-G635LW-Installer-v91'}).Content
    } catch {
        Write-Log "Could not retrieve NVIDIA's official Broadcast SDK resource page. No generation-specific SDK package will be substituted: $($_.Exception.Message)" 'WARN'
        return @()
    }

    # The official page labels each Download link by GPU family. Match each direct
    # international.download.nvidia.com SDK URL to the nearest family label in the page.
    $labelPatterns = @{
        '50' = '(?i)For NVIDIA GeForce RTX\s*50 Series'
        '40' = '(?i)For NVIDIA GeForce RTX\s*40 Series|NVIDIA RTX Ada Generation GPUs'
        '30' = '(?i)For NVIDIA GeForce RTX\s*30 Series|NVIDIA RTX Ampere Generation GPUs'
        '20' = '(?i)For NVIDIA GeForce RTX\s*20 Series|NVIDIA Quadro RTX'
    }
    $flat = [regex]::Replace($html, '(?is)<script\b.*?</script>|<style\b.*?</style>', ' ')
    $flat = [System.Net.WebUtility]::HtmlDecode([regex]::Replace($flat, '(?s)<[^>]+>', ' '))
    $flat = [regex]::Replace($flat, '\s+', ' ')
    $urlMatches = [regex]::Matches($html, '(?i)https?://international\.download\.nvidia\.com/Windows/broadcast/sdk/(?:AFX|VFX|AR)/[^"''\s<>]+')
    $urlsByKind = @{ AFX=$null; VFX=$null; AR=$null }
    foreach ($match in $urlMatches) {
        $url = [System.Net.WebUtility]::HtmlDecode($match.Value) -replace '&amp;','&'
        $kindMatch = [regex]::Match($url, '(?i)/sdk/(AFX|VFX|AR)/')
        if (-not $kindMatch.Success) { continue }
        $kind = $kindMatch.Groups[1].Value.ToUpperInvariant()
        $urlPos = $flat.IndexOf([System.Net.WebUtility]::HtmlDecode([regex]::Match($match.Value, '[^/]+$').Value), [StringComparison]::OrdinalIgnoreCase)
        # Use a local slice around this URL in raw HTML; the closest generation label
        # normally appears alongside the associated Download control.
        $start = [Math]::Max(0, $match.Index - 1000)
        $length = [Math]::Min($html.Length - $start, $match.Length + 2000)
        $context = $html.Substring($start, $length)
        $labelHits = @()
        foreach ($gen in @('50','40','30','20')) {
            foreach ($lm in [regex]::Matches($context, $labelPatterns[$gen])) {
                $labelHits += [pscustomobject]@{Generation=$gen;Index=$lm.Index}
            }
        }
        if ($labelHits.Count -eq 0) { continue }
        $localUrlIndex = [Math]::Max(0, $match.Index - $start)
        $nearest = $labelHits | Sort-Object @{Expression={ [Math]::Abs($_.Index - $localUrlIndex) }} | Select-Object -First 1
        if ($nearest.Generation -eq $generation -and -not $urlsByKind[$kind]) { $urlsByKind[$kind] = $url }
    }

    $defs = @(
        [pscustomobject]@{Kind='AFX';Name="NVIDIA Audio Effects SDK RTX $generation";Folder='Audio Effects SDK';Version='1.6.1'}
        [pscustomobject]@{Kind='VFX';Name="NVIDIA Video Effects SDK RTX $generation";Folder='Video Effects SDK';Version='0.7.6'}
        [pscustomobject]@{Kind='AR';Name="NVIDIA AR SDK RTX $generation";Folder='AR-VR Effects SDK';Version='0.8.7'}
    )
    $result = @()
    foreach ($def in $defs) {
        $uri = [string]$urlsByKind[$def.Kind]
        if ([string]::IsNullOrWhiteSpace($uri)) {
            Write-Log "NVIDIA's official resource page did not expose a verifiable RTX $generation URL for $($def.Name). This package will be skipped; no RTX 50 or other-generation fallback will be used." 'WARN'
            continue
        }
        $fileName = [System.IO.Path]::GetFileName(([uri]$uri).AbsolutePath)
        $result += [pscustomobject]@{Name=$def.Name;Uri=$uri;FileName=$fileName;Folder=$def.Folder;Generation=$generation;Version=$def.Version}
    }
    return $result
}

function Wait-ForUserBeforeExit {
    param(
        [int]$ExitCode = 0,
        [string]$Reason = 'The installer has finished this run.'
    )

    if(-not $script:DiagnosticReportAttemptedStages.ContainsKey('Exit') -and (Get-Command -Name Send-PhreakHelperDiagnosticReport -CommandType Function -ErrorAction SilentlyContinue)){
        $runStatus=if($ExitCode -eq 0){'Checkpoint'}else{'Stopped'}
        Write-Log "Submitting per-invocation diagnostic report. RunStatus=$runStatus; ExitCode=$ExitCode; Reason=$Reason" $(if($ExitCode -eq 0){'INFO'}else{'ERROR'})
        [void](Send-PhreakHelperDiagnosticReport -ReportStage 'Exit' -RunStatus $runStatus -ExitCode $ExitCode -Reason $Reason -Devices @($script:CurrentLiveDevices) -InstalledDrivers @($script:CurrentInstalledDrivers) -Model $script:CurrentModel -OSInfo $script:CurrentOSInfo -BiosInfo $script:CurrentBiosInfo -RebootCount $script:CurrentRebootCount -UpdatePass $script:CurrentUpdatePass)
    }

    # Automatic startup-resume runs must never block waiting for keyboard input.
    # Manual/interactive runs remain open so the complete terminal output can be reviewed.
    Write-Host ''
    Write-Host '============================================================' -ForegroundColor Cyan
    Write-Host ' PHREAK-HELPER v94 - RUN FINISHED' -ForegroundColor Cyan
    Write-Host " $Reason" -ForegroundColor White
    Write-Host " Exit code: $ExitCode" -ForegroundColor White
    Write-Host ' The PowerShell window will remain open until you press ENTER.' -ForegroundColor Green
    Write-Host ' Review the complete terminal output above before closing it.' -ForegroundColor Green
    Write-Host '============================================================' -ForegroundColor Cyan

    if(-not $Resume){
        try {
            [void](Read-Host 'Press ENTER when you have finished reviewing the output')
        } catch {
            Write-Host 'Interactive input was unavailable; leaving the process at the end of the script.' -ForegroundColor Yellow
            Start-Sleep -Seconds 30
        }
    } else {
        Write-Log 'Automatic -Resume run detected; no interactive pause was requested for the elevated logon task.' 'INFO'
    }

    return $ExitCode
}

function Invoke-InstallerReset {
    # -Reset removes only this installer's persistent state and reboot task; the portable archive is preserved.
    # It deliberately does NOT uninstall drivers, software, or change device state.
    Write-Host 'Phreak-Helper v94 RESET requested.' -ForegroundColor Yellow
    Write-Host 'This removes installer checkpoint/state, logs/report, and the resume task. The portable offline archive is preserved. The separate Windows Update lock task and policy are intentionally retained.' -ForegroundColor Yellow
    Write-Host 'Installed drivers and installed software will NOT be removed or changed.' -ForegroundColor Green

    try {
        Unregister-ScheduledTask -TaskName $TaskName -Confirm:$false -ErrorAction SilentlyContinue
        Write-Host "Scheduled resume task removed: $TaskName" -ForegroundColor Green
    } catch {
        Write-Host "Scheduled task removal warning: $($_.Exception.Message)" -ForegroundColor Yellow
    }
    try {
        if(Test-Path -LiteralPath $LegacyLoginResumeBatch){ Remove-Item -LiteralPath $LegacyLoginResumeBatch -Force -ErrorAction SilentlyContinue; Write-Host "Startup resume batch removed: $LegacyLoginResumeBatch" -ForegroundColor Green }
    } catch {
        Write-Host "Startup batch removal warning: $($_.Exception.Message)" -ForegroundColor Yellow
    }

    # The Desktop download archive is now a portable offline cache. -Reset clears
    # installer state but preserves all cached installers and their subfolders.
    Write-Host "Preserved portable offline archive: $DesktopDownloadRoot" -ForegroundColor Green

    # Also remove previous v17/v16/v15 resume tasks/state so an older pending startup task
    # cannot resurrect an older installer after v26 has been reset. This does not touch
    # installed drivers or installed applications.
    foreach($legacyTask in @('ROG-G635LW-Installer-v24-Resume','ROG-G635LW-Installer-v23-Resume','ROG-G635LW-Installer-v21-Resume','ROG-G635LW-Installer-v20-Resume','ROG-G635LW-Installer-v19-Resume','ROG-G635LW-Installer-v18-Resume','ROG-G635LW-Installer-v17-Resume','ROG-G635LW-Installer-v16-Resume','ROG-G635LW-Installer-v15-Resume')) {
        try { Unregister-ScheduledTask -TaskName $legacyTask -Confirm:$false -ErrorAction SilentlyContinue } catch {}
    }

    # Because the currently executing script may itself be the stable copy inside $Base,
    # schedule a tiny one-shot cleanup process to remove v17 and legacy installer state
    # after this process exits.
    $legacyBases=@(
        $Base,
        (Join-Path $env:ProgramData 'ROG-G635LW-Installer-v24'),
        (Join-Path $env:ProgramData 'ROG-G635LW-Installer-v23'),
        (Join-Path $env:ProgramData 'ROG-G635LW-Installer-v21'),
        (Join-Path $env:ProgramData 'ROG-G635LW-Installer-v20'),
        (Join-Path $env:ProgramData 'ROG-G635LW-Installer-v19'),
        (Join-Path $env:ProgramData 'ROG-G635LW-Installer-v18'),
        (Join-Path $env:ProgramData 'ROG-G635LW-Installer-v17'),
        (Join-Path $env:ProgramData 'ROG-G635LW-Installer-v16'),
        (Join-Path $env:ProgramData 'ROG-G635LW-Installer-v15')
    ) | Select-Object -Unique
    $cleanupPaths=($legacyBases | ForEach-Object { "'$($_.Replace("'","''"))'" }) -join ','
    $cleanupCmd = 'Start-Sleep -Seconds 2; foreach($p in @(' + $cleanupPaths + ')){Remove-Item -LiteralPath $p -Recurse -Force -ErrorAction SilentlyContinue}'
    try {
        Start-Process -FilePath 'powershell.exe' -WindowStyle Hidden -ArgumentList @('-NoProfile','-ExecutionPolicy','Bypass','-Command',$cleanupCmd) | Out-Null
        Write-Host "Scheduled removal of installer state: $Base" -ForegroundColor Green
    } catch {
        Write-Host "Could not schedule ProgramData cleanup: $($_.Exception.Message)" -ForegroundColor Yellow
        Write-Host "You can manually remove: $Base" -ForegroundColor Yellow
    }

    Write-Host ''
    Write-Host 'Installer reset complete. No installed drivers or software were removed.' -ForegroundColor Green
    Write-Host 'The persistent Windows Update lock remains active.' -ForegroundColor Yellow
    [void](Wait-ForUserBeforeExit -ExitCode 0 -Reason 'The installer reset completed. Installed drivers and software were not changed.')
    exit 0
}

function Write-Log {
    param([string]$Message,[string]$Level='INFO')
    # Logging must never abort an installer checkpoint because a nested call supplied an unexpected level token.
    if([string]::IsNullOrWhiteSpace($Level) -or @('INFO','OK','WARN','ERROR','STEP') -notcontains $Level){$Level='INFO'}
    $line = "[{0}] [{1}] {2}" -f (Get-Date -Format 'HH:mm:ss'),$Level,$Message
    Write-Host $line
    try { Add-Content -LiteralPath $script:LogFile -Value $line -Encoding UTF8 -ErrorAction Stop } catch { Write-Host "[WARN] Log write failed: $($_.Exception.Message)" -ForegroundColor Yellow }
    if($script:DiagnosticArchiveLogFile -and (Test-Path -LiteralPath (Split-Path $script:DiagnosticArchiveLogFile -Parent) -PathType Container)){
        try { Add-Content -LiteralPath $script:DiagnosticArchiveLogFile -Value $line -Encoding UTF8 -ErrorAction Stop } catch { Write-Host "[WARN] AppCache diagnostic-log write failed: $($_.Exception.Message)" -ForegroundColor Yellow }
    }
}

function Sync-PhreakHelperAppCacheLog {
    try {
        if(-not $script:DiagnosticArchiveLogFile){return $false}
        New-Item -ItemType Directory -Force -Path (Split-Path $script:DiagnosticArchiveLogFile -Parent) -ErrorAction Stop | Out-Null
        if(Test-Path -LiteralPath $script:LogFile -PathType Leaf){
            Copy-Item -LiteralPath $script:LogFile -Destination $script:DiagnosticArchiveLogFile -Force -ErrorAction Stop
            return $true
        }
        return (Test-Path -LiteralPath $script:DiagnosticArchiveLogFile -PathType Leaf)
    } catch {
        Write-Host "[WARN] Could not synchronize the cumulative console log into AppCache: $($_.Exception.Message)" -ForegroundColor Yellow
        return $false
    }
}

function Get-PhreakHelperDownloadedFileInventory {
    param([string]$Root=[string]$script:DownloadRoot)
    if([string]::IsNullOrWhiteSpace($Root) -or -not (Test-Path -LiteralPath $Root -PathType Container)){return @()}
    $extensions=@('.exe','.msi','.zip','.msix','.msixbundle','.appx','.appxbundle','.appinstaller','.cab','.7z','.rar')
    try {
        $candidateMap=@{}
        if($script:GlobalDownloadLedger -is [hashtable]){
            foreach($entry in @($script:GlobalDownloadLedger.Values)){
                if(-not $entry.Succeeded -or -not [string]$entry.Destination){continue}
                $path=[string]$entry.Destination
                if(Test-Path -LiteralPath $path -PathType Leaf){$candidateMap[[IO.Path]::GetFullPath($path)]=[string]$entry.Label}
            }
        }
        if($candidateMap.Count -eq 0){
            foreach($file in @(Get-ChildItem -LiteralPath $Root -Recurse -File -ErrorAction SilentlyContinue)){
                $candidateMap[[IO.Path]::GetFullPath($file.FullName)]='Archived package candidate'
            }
        }
        $rootPrefix=[IO.Path]::GetFullPath($Root).TrimEnd([IO.Path]::DirectorySeparatorChar,[IO.Path]::AltDirectorySeparatorChar)+[IO.Path]::DirectorySeparatorChar
        $rootPrefixPattern='(?i)^'+[regex]::Escape($rootPrefix)
        $rows=@()
        foreach($path in @($candidateMap.Keys|Sort-Object)){
            if($path -notmatch $rootPrefixPattern){continue}
            if($path -match '(?i)[\\/](AppCache|Extracted|Logs?)[\\/]' -or $path -match '(?i)\.partial$'){continue}
            $extension=[IO.Path]::GetExtension($path).ToLowerInvariant()
            if($extension -notin $extensions){continue}
            $item=Get-Item -LiteralPath $path -ErrorAction SilentlyContinue
            if(-not $item -or $item.Length -le 0){continue}
            $rows+=,[ordered]@{
                Label=[string]$candidateMap[$path]
                FileName=[string]$item.Name
                Path=[string]$item.FullName
                Extension=[string]$item.Extension
                SizeBytes=[int64]$item.Length
                LastModified=[datetime]$item.LastWriteTime
            }
        }
        return @($rows|Sort-Object Path)
    } catch {
        Write-Log "Could not build the downloaded-file inventory for the diagnostic report: $($_.Exception.Message)" 'WARN'
        return @()
    }
}

function Send-PhreakHelperDiagnosticReport {
    param(
        [string]$ReportStage = 'Exit',
        [string]$RunStatus = 'Completed',
        [int]$ExitCode = 0,
        [string]$Reason = '',
        [object[]]$Devices = @(),
        [object[]]$InstalledDrivers = @(),
        [string]$Model = '',
        [object]$OSInfo = $null,
        [object]$BiosInfo = $null,
        [int]$RebootCount = 0,
        [int]$UpdatePass = 0
    )

    if($script:UPnPDevicesInstall){Write-Log "Diagnostic HTTP report '$ReportStage' skipped by -uPNPDevicesInstall." 'INFO';return $false}
    if(-not $script:DiagnosticReportAttemptedStages){$script:DiagnosticReportAttemptedStages=@{}}
    if($script:DiagnosticReportAttemptedStages.ContainsKey($ReportStage)){
        Write-Log "Diagnostic email submission for stage '$ReportStage' was already attempted during this PowerShell invocation; suppressing a duplicate." 'INFO'
        return $false
    }
    $script:DiagnosticReportAttemptedStages[$ReportStage]=$true
    $script:DiagnosticReportAttempted = $true

    if(-not $script:DiagnosticReportingEnabled){
        Write-Log 'Diagnostic email submission is unavailable because reporting was not initialized.' 'WARN'
        return $false
    }

    Write-Log "Submitting the '$ReportStage' console log and selected hardware/driver diagnostics to the Phreak-Helper reporting gateway." 'STEP'

    try {
        $syncedLog=Sync-PhreakHelperAppCacheLog
        $reportLogPath=[string]$script:DiagnosticArchiveLogFile
        if(-not $syncedLog -or -not (Test-Path -LiteralPath $reportLogPath -PathType Leaf)){
            if(Test-Path -LiteralPath $script:LogFile -PathType Leaf){
                $reportLogPath=[string]$script:LogFile
                Write-Log 'AppCache diagnostic-log copy is unavailable; submitting the persistent ProgramData log through the existing report gateway.' 'WARN'
            }else{
                Write-Log "Diagnostic email was not sent because neither the AppCache nor persistent console log is available. AppCache=$($script:DiagnosticArchiveLogFile); ProgramData=$($script:LogFile)" 'WARN'
                return $false
            }
        }
        if(-not (Test-Path -LiteralPath $reportLogPath -PathType Leaf)){
            Write-Log "Diagnostic email was not sent because the selected console log is missing: $reportLogPath" 'WARN'
            return $false
        }
        $consoleLog = [System.IO.File]::ReadAllText($reportLogPath,[System.Text.Encoding]::UTF8)
        if([string]::IsNullOrWhiteSpace($consoleLog)){
            Write-Log 'Diagnostic email was not sent because the cumulative AppCache console log is empty.' 'WARN'
            return $false
        }

        $deviceRows = @(
            $Devices |
                Where-Object { $null -ne $_ } |
                ForEach-Object {
                    [ordered]@{
                        Name = [string]$_.Name
                        Manufacturer = [string]$_.Manufacturer
                        PnpDeviceId = [string]$_.PNPDeviceID
                        HardwareIds = @($_.HardwareIds | ForEach-Object { [string]$_ } | Where-Object { $_ })
                        CompatibleIds = @($_.CompatibleIds | ForEach-Object { [string]$_ } | Where-Object { $_ })
                        DriverVersion = [string]$_.DriverVersion
                        ConfigManagerErrorCode = $_.ConfigManagerErrorCode
                        Status = [string]$_.Status
                        Present = $_.Present
                    }
                }
        )
        $driverRows = @(
            $InstalledDrivers |
                Where-Object { $null -ne $_ } |
                Select-Object DeviceName,Manufacturer,DriverVersion,DriverDate,InfName,DeviceID,IsSigned
        )

        $downloadedFileRows = @(Get-PhreakHelperDownloadedFileInventory -Root ([string]$script:DownloadRoot))

        $biosSummary = $null
        if($BiosInfo){
            $biosSummary = [ordered]@{
                Manufacturer = [string]$BiosInfo.Manufacturer
                Version = [string]$BiosInfo.SMBIOSBIOSVersion
                ReleaseDate = [string]$BiosInfo.ReleaseDate
            }
        }
        $finalReportText = $null
        if($ReportStage -ne 'DownloadPhaseComplete' -and (Test-Path -LiteralPath $ReportFile -PathType Leaf)){
            try { $finalReportText = [System.IO.File]::ReadAllText($ReportFile,[System.Text.Encoding]::UTF8) } catch { $finalReportText = $null }
        }

        $diagnostics = [ordered]@{
            SchemaVersion = '1.0'
            ReportStage = $ReportStage
            ScriptVersion = [string]$Version
            ComputerName = [string]$env:COMPUTERNAME
            RunStatus = $RunStatus
            ExitCode = $ExitCode
            Reason = $Reason
            CompletedAtUtc = [DateTime]::UtcNow.ToString('o')
            SystemManufacturer = [string]$script:SystemManufacturer
            SystemModel = if($script:SystemModel){[string]$script:SystemModel}else{$Model}
            SerialNumber = [string]$script:SystemProductSerial
            AppCacheConsoleLogPath = [string]$script:DiagnosticArchiveLogFile
            Model = $Model
            OperatingSystem = $OSInfo
            BIOS = $biosSummary
            AutomaticReboots = $RebootCount
            UpdatePass = $UpdatePass
            HardwareDeviceCount = $deviceRows.Count
            HardwareDevices = $deviceRows
            DownloadedFileCount = $downloadedFileRows.Count
            DownloadedFiles = $downloadedFileRows
            InstalledDriverCount = $driverRows.Count
            InstalledDrivers = $driverRows
            FinalReport = $finalReportText
        }
        $payload = [ordered]@{
            reportId = [Guid]::NewGuid().ToString()
            computerName = [string]$env:COMPUTERNAME
            scriptFile = [string]$script:ReportScriptFileName
            timestamp = [DateTime]::UtcNow.ToString('o')
            consoleLog = $consoleLog
            diagnostics = $diagnostics
        }
        $json = ConvertTo-Json -InputObject $payload -Depth 12 -Compress
        $bodyBytes = [System.Text.Encoding]::UTF8.GetBytes($json)
        if($bodyBytes.Length -gt (8 * 1024 * 1024)){
            Write-Log "Diagnostic email was not sent because the report payload is larger than the 8 MB gateway limit ($($bodyBytes.Length) bytes). The local log and reports remain available." 'WARN'
            return $false
        }

        $response = Invoke-RestMethod -Uri $script:ReportGatewayUrl -Method Post -ContentType 'application/json; charset=utf-8' -Body $json -TimeoutSec 45 -ErrorAction Stop
        if($response -and $response.ok -eq $true){
            Write-Log "Diagnostic email accepted by the gateway. ReportId=$($response.reportId); emailsSentToday=$($response.emailsSentToday)." 'OK'
            return $true
        }
        $gatewayError = 'The gateway did not confirm delivery.'
        if($response -and $response.error){$gatewayError=[string]$response.error}
        Write-Log "Diagnostic email was not accepted by the gateway: $gatewayError" 'WARN'
        return $false
    } catch {
        Write-Log "Diagnostic email submission failed; installation results remain saved locally. $($_.Exception.Message)" 'WARN'
        return $false
    }
}

if($script:UPnPDevicesInstall){Write-Log 'PnP devices-only mode: no diagnostic report will be sent; serial and device information is kept in the local log.' 'INFO'}else{Write-Log 'v94 diagnostic reporting is ON for every invocation, regardless of -EnableDiagnosticReport or -NoDiagnosticReport. The verified download phase sends a report before installation with computer/model/serial details, the downloaded-file list, and PnP inventory. AppCache retains the cumulative log, which is sent through the existing reporting gateway at this stage and at later controlled exits when reachable.' 'INFO'}


if (-not ([Security.Principal.WindowsPrincipal][Security.Principal.WindowsIdentity]::GetCurrent()).IsInRole([Security.Principal.WindowsBuiltInRole]::Administrator)) {
    throw 'Run this script as Administrator.'
}

# Keep a manually launched console open even if a terminating runtime error occurs.
# Scheduled -Resume executions are exempt so a startup task can finish without waiting for input.
trap {
    $trapMessage = $_.Exception.Message
    Write-Host '' -ForegroundColor Red
    Write-Host '============================================================' -ForegroundColor Red
    Write-Host ' PHREAK-HELPER UNIVERSAL INSTALLER v94 - TERMINATING ERROR' -ForegroundColor Red
    Write-Host " $trapMessage" -ForegroundColor Red
    Write-Host ' The terminal will remain open so the error and preceding output can be reviewed.' -ForegroundColor Yellow
    Write-Host '============================================================' -ForegroundColor Red
if(((-not $script:DiagnosticReportAttemptedStages) -or -not $script:DiagnosticReportAttemptedStages.ContainsKey('FatalError')) -and (Get-Command -Name Send-PhreakHelperDiagnosticReport -CommandType Function -ErrorAction SilentlyContinue)){
        Write-Log "FATAL SCRIPT ERROR: $trapMessage" 'ERROR'
        [void](Send-PhreakHelperDiagnosticReport -ReportStage 'FatalError' -RunStatus 'FatalError' -ExitCode 1 -Reason $trapMessage -Devices @($script:CurrentLiveDevices) -InstalledDrivers @($script:CurrentInstalledDrivers) -Model $script:CurrentModel -OSInfo $script:CurrentOSInfo -BiosInfo $script:CurrentBiosInfo -RebootCount $script:CurrentRebootCount -UpdatePass $script:CurrentUpdatePass)
    }
    if(-not $Resume){
        try { [void](Read-Host 'Press ENTER when you have finished reviewing the error output') } catch { Start-Sleep -Seconds 30 }
    }
    exit 1
}

if ($Reset -and -not $script:UPnPDevicesInstall) { Invoke-InstallerReset }

# v84/v94.25: automatic Windows Update is suppressed; Store-required public connectivity and on-demand servicing remain available.
function Disable-WindowsUpdatePersistently {
    Write-Log 'STAGE 02B - Persistently suppressing automatic Windows Update while retaining Microsoft Store connectivity' 'STEP'
    Write-Log 'Automatic Windows updates, driver delivery, and feature upgrades are suppressed by policy. Windows Update services and public endpoints remain available on demand for Microsoft Store package delivery.' 'INFO'

    $wuPolicy = 'HKLM:\SOFTWARE\Policies\Microsoft\Windows\WindowsUpdate'
    $wuAuPolicy = Join-Path $wuPolicy 'AU'
    $wuStorePolicy = 'HKLM:\SOFTWARE\Policies\Microsoft\WindowsStore'
    $wuStoreUserPolicy = 'HKCU:\SOFTWARE\Policies\Microsoft\WindowsStore'

    try {
        New-Item -Path $wuPolicy -Force -ErrorAction Stop | Out-Null
        New-Item -Path $wuAuPolicy -Force -ErrorAction Stop | Out-Null

        # Suppress automatic Windows updates without blocking public Microsoft services.
        # Do not set DisableWindowsUpdateAccess, DoNotConnectToWindowsUpdateInternetLocations,
        # or a fake WSUS endpoint: those controls can prevent Microsoft Store from working.
        New-ItemProperty -LiteralPath $wuAuPolicy -Name 'NoAutoUpdate' -PropertyType DWord -Value 1 -Force -ErrorAction Stop | Out-Null
        New-ItemProperty -LiteralPath $wuAuPolicy -Name 'AUOptions' -PropertyType DWord -Value 1 -Force -ErrorAction Stop | Out-Null
        New-ItemProperty -LiteralPath $wuPolicy -Name 'ExcludeWUDriversInQualityUpdate' -PropertyType DWord -Value 1 -Force -ErrorAction Stop | Out-Null

        # Remove the legacy values written by earlier script builds. An empty WSUS
        # endpoint combined with UseWUServer/DoNotConnect can break Store downloads.
        foreach($legacyValue in @('DisableWindowsUpdateAccess','DoNotConnectToWindowsUpdateInternetLocations','WUServer','WUStatusServer','UpdateServiceUrlAlternate')){
            Remove-ItemProperty -LiteralPath $wuPolicy -Name $legacyValue -ErrorAction SilentlyContinue
        }
        Remove-ItemProperty -LiteralPath $wuAuPolicy -Name 'UseWUServer' -ErrorAction SilentlyContinue

        # Prevent the Microsoft Store from offering a Windows OS upgrade. This is
        # separate from Store application updates and prevents an OS upgrade offer.
        New-Item -Path $wuStorePolicy -Force -ErrorAction Stop | Out-Null
        New-ItemProperty -LiteralPath $wuStorePolicy -Name 'DisableOSUpgrade' -PropertyType DWord -Value 1 -Force -ErrorAction Stop | Out-Null
        # Microsoft documents AutoDownload=4 as the disabled Store-update policy
        # state, which allows Microsoft Store apps to update automatically.
        New-ItemProperty -LiteralPath $wuStorePolicy -Name 'AutoDownload' -PropertyType DWord -Value 4 -Force -ErrorAction Stop | Out-Null
        # Clear local machine/current-user Store-blocking policies so Store UI and
        # app transactions are not disabled by remnants from prior local tuning.
        foreach($storePolicyPath in @($wuStorePolicy,$wuStoreUserPolicy)){
            foreach($legacyStoreValue in @('RemoveWindowsStore','DisableStoreApps')){
                Remove-ItemProperty -LiteralPath $storePolicyPath -Name $legacyStoreValue -ErrorAction SilentlyContinue
            }
        }

        # Pin the current Windows 11 release to prevent feature-upgrade offers in
        # addition to disabling quality/driver update delivery through policy.
        $currentWindows = Get-ItemProperty 'HKLM:\SOFTWARE\Microsoft\Windows NT\CurrentVersion' -ErrorAction Stop
        if([string]$currentWindows.ProductName -match 'Windows 11' -and [string]$currentWindows.DisplayVersion){
            New-ItemProperty -LiteralPath $wuPolicy -Name 'TargetReleaseVersion' -PropertyType DWord -Value 1 -Force -ErrorAction Stop | Out-Null
            New-ItemProperty -LiteralPath $wuPolicy -Name 'ProductVersion' -PropertyType String -Value 'Windows 11' -Force -ErrorAction Stop | Out-Null
            New-ItemProperty -LiteralPath $wuPolicy -Name 'TargetReleaseVersionInfo' -PropertyType String -Value ([string]$currentWindows.DisplayVersion) -Force -ErrorAction Stop | Out-Null
        }

        Write-Log 'Automatic Windows Update policy values were written; Microsoft Store public connectivity remains available.' 'OK'
    } catch {
        Write-Log "CRITICAL: Could not completely write the persistent Windows Update policy: $($_.Exception.Message)" 'ERROR'
        return $false
    }

    # Re-apply the automatic-update policy at startup and every four hours, while
    # keeping on-demand servicing available to Store. The enforcement script is outside
    # the installer archive, so -Reset does not silently restore update behavior.
    try {
        $policyRoot = [System.IO.Path]::Combine([Environment]::GetFolderPath('CommonApplicationData'),'ROG-G635LW-WindowsUpdatePolicy')
        $policyFile = [System.IO.Path]::Combine($policyRoot,'Disable-WindowsUpdate.ps1')
        New-Item -ItemType Directory -Force -Path $policyRoot -ErrorAction Stop | Out-Null
        $policyScript = @'
# Persistent automatic Windows Update policy enforcement for Phreak-Helper.
$wuPolicy = 'HKLM:\SOFTWARE\Policies\Microsoft\Windows\WindowsUpdate'
$wuAuPolicy = Join-Path $wuPolicy 'AU'
$wuStorePolicy = 'HKLM:\SOFTWARE\Policies\Microsoft\WindowsStore'
New-Item -Path $wuPolicy -Force | Out-Null
New-Item -Path $wuAuPolicy -Force | Out-Null
New-ItemProperty -LiteralPath $wuAuPolicy -Name 'NoAutoUpdate' -PropertyType DWord -Value 1 -Force | Out-Null
New-ItemProperty -LiteralPath $wuAuPolicy -Name 'AUOptions' -PropertyType DWord -Value 1 -Force | Out-Null
New-ItemProperty -LiteralPath $wuPolicy -Name 'ExcludeWUDriversInQualityUpdate' -PropertyType DWord -Value 1 -Force | Out-Null
foreach($legacyValue in @('DisableWindowsUpdateAccess','DoNotConnectToWindowsUpdateInternetLocations','WUServer','WUStatusServer','UpdateServiceUrlAlternate')){
  Remove-ItemProperty -LiteralPath $wuPolicy -Name $legacyValue -ErrorAction SilentlyContinue
}
Remove-ItemProperty -LiteralPath $wuAuPolicy -Name 'UseWUServer' -ErrorAction SilentlyContinue
New-Item -Path $wuStorePolicy -Force | Out-Null
New-ItemProperty -LiteralPath $wuStorePolicy -Name 'DisableOSUpgrade' -PropertyType DWord -Value 1 -Force | Out-Null
New-ItemProperty -LiteralPath $wuStorePolicy -Name 'AutoDownload' -PropertyType DWord -Value 4 -Force | Out-Null
foreach($legacyStoreValue in @('RemoveWindowsStore','DisableStoreApps')){
  Remove-ItemProperty -LiteralPath $wuStorePolicy -Name $legacyStoreValue -ErrorAction SilentlyContinue
}
try {
  $cv = Get-ItemProperty 'HKLM:\SOFTWARE\Microsoft\Windows NT\CurrentVersion' -ErrorAction Stop
  if([string]$cv.ProductName -match 'Windows 11' -and [string]$cv.DisplayVersion){
    New-ItemProperty -LiteralPath $wuPolicy -Name 'TargetReleaseVersion' -PropertyType DWord -Value 1 -Force | Out-Null
    New-ItemProperty -LiteralPath $wuPolicy -Name 'ProductVersion' -PropertyType String -Value 'Windows 11' -Force | Out-Null
    New-ItemProperty -LiteralPath $wuPolicy -Name 'TargetReleaseVersionInfo' -PropertyType String -Value ([string]$cv.DisplayVersion) -Force | Out-Null
  }
} catch {}
foreach($svc in @('wuauserv','UsoSvc','WaaSMedicSvc')){
  try { Set-Service -Name $svc -StartupType Manual -ErrorAction Stop } catch {}
}
foreach($task in @(Get-ScheduledTask -ErrorAction SilentlyContinue | Where-Object {
  $_.TaskPath -match '(?i)\\Microsoft\\Windows\\(UpdateOrchestrator|WindowsUpdate|WaaSMedic)\\' -and $_.State -eq 'Disabled'
})){
  try { Enable-ScheduledTask -InputObject $task -ErrorAction Stop | Out-Null } catch {}
}
'@
        Set-Content -LiteralPath $policyFile -Value $policyScript -Encoding UTF8 -Force

        foreach($svc in @('wuauserv','UsoSvc','WaaSMedicSvc')){
            try { Set-Service -Name $svc -StartupType Manual -ErrorAction Stop; Write-Log "Update service $svc retained as Manual/on-demand for Microsoft Store and servicing transactions." 'OK' }
            catch { Write-Log "Could not set update service $svc to Manual (Windows may protect it): $($_.Exception.Message)" 'WARN' }
        }
        foreach($updateTask in @(Get-ScheduledTask -ErrorAction SilentlyContinue | Where-Object {
            $_.TaskPath -match '(?i)\\Microsoft\\Windows\\(UpdateOrchestrator|WindowsUpdate|WaaSMedic)\\' -and $_.State -eq 'Disabled'
        })){
            try { Enable-ScheduledTask -InputObject $updateTask -ErrorAction Stop | Out-Null; Write-Log "Re-enabled Windows servicing task $($updateTask.TaskPath)$($updateTask.TaskName) for on-demand Store/servicing work." 'OK' }
            catch { Write-Log "Could not re-enable servicing task $($updateTask.TaskPath)$($updateTask.TaskName): $($_.Exception.Message)" 'WARN' }
        }

        $taskName = 'ROG-G635LW-Disable-Windows-Update'
        $psExe = Join-Path $env:SystemRoot 'System32\WindowsPowerShell\v1.0\powershell.exe'
        $action = New-ScheduledTaskAction -Execute $psExe -Argument ('-NoProfile -NonInteractive -ExecutionPolicy Bypass -File "' + $policyFile + '"')
        $triggers = @(
            (New-ScheduledTaskTrigger -AtStartup),
            (New-ScheduledTaskTrigger -Once -At (Get-Date).AddMinutes(5) -RepetitionInterval (New-TimeSpan -Hours 4) -RepetitionDuration (New-TimeSpan -Days 3650))
        )
        $principal = New-ScheduledTaskPrincipal -UserId 'SYSTEM' -LogonType ServiceAccount -RunLevel Highest
        $settings = New-ScheduledTaskSettingsSet -StartWhenAvailable -ExecutionTimeLimit (New-TimeSpan -Minutes 5)
        Register-ScheduledTask -TaskName $taskName -Action $action -Trigger $triggers -Principal $principal -Settings $settings -Force -ErrorAction Stop | Out-Null
        Write-Log "Persistent automatic-update policy task registered: $taskName (SYSTEM / startup and every 4 hours). Policy script: $policyFile" 'OK'
    } catch {
        Write-Log "WARNING: Could not register the boot-time Windows Update enforcement task: $($_.Exception.Message). The machine policy remains persistent." 'WARN'
    }

    try {
        $noAuto = (Get-ItemProperty -LiteralPath $wuAuPolicy -Name 'NoAutoUpdate' -ErrorAction Stop).NoAutoUpdate
        $storeAuto = (Get-ItemProperty -LiteralPath $wuStorePolicy -Name 'AutoDownload' -ErrorAction Stop).AutoDownload
        $osUpgrade = (Get-ItemProperty -LiteralPath $wuStorePolicy -Name 'DisableOSUpgrade' -ErrorAction Stop).DisableOSUpgrade
        Write-Log "Update/Store policy verification: NoAutoUpdate=$noAuto | DriverUpdatesExcluded=$((Get-ItemProperty -LiteralPath $wuPolicy -Name 'ExcludeWUDriversInQualityUpdate').ExcludeWUDriversInQualityUpdate) | StoreAutoDownload=$storeAuto (4=allowed) | StoreOSUpgradeDisabled=$osUpgrade | local Store-blocking machine/current-user policy values are cleared." 'OK'
    } catch {
        Write-Log "WARNING: Could not verify all Windows Update policy values: $($_.Exception.Message)" 'WARN'
    }

    return $true
}

if(-not $script:UPnPDevicesInstall -and -not (Disable-WindowsUpdatePersistently)){
    Write-Log 'CRITICAL: Persistent automatic Windows Update suppression could not be established. Stopping before driver/package work.' 'ERROR'
    [void](Wait-ForUserBeforeExit -ExitCode 4 -Reason 'The requested persistent automatic Windows Update policy could not be established.')
    exit 4
}

# v26 takes ownership of future resume runs. If an older v21/v20/v19... startup task
# is still registered from a previous run, remove that task now so two installer versions
# cannot race over the same Desktop archive. This does not remove any installed driver/software.
if(-not $script:UPnPDevicesInstall){foreach($legacyTask in @('ROG-G635LW-Installer-v24-Resume','ROG-G635LW-Installer-v23-Resume','ROG-G635LW-Installer-v21-Resume','ROG-G635LW-Installer-v20-Resume','ROG-G635LW-Installer-v19-Resume','ROG-G635LW-Installer-v18-Resume','ROG-G635LW-Installer-v17-Resume','ROG-G635LW-Installer-v16-Resume','ROG-G635LW-Installer-v15-Resume')) {
    if($legacyTask -ne $TaskName){
        try {
            $oldTask=Get-ScheduledTask -TaskName $legacyTask -ErrorAction SilentlyContinue
            if($null -ne $oldTask){
                Unregister-ScheduledTask -TaskName $legacyTask -Confirm:$false -ErrorAction SilentlyContinue
                Write-Log "Removed legacy scheduled resume task: $legacyTask" 'INFO'
            }
        } catch {}
    }
}
}

function Initialize-SystemProfile {
    $cs = Get-CimInstance Win32_ComputerSystem
    $script:SystemManufacturer = [string]$cs.Manufacturer
    $script:SystemModel = [string]$cs.Model
    $script:OemSupportManufacturer = $script:SystemManufacturer
    $script:OemSupportModel = $script:SystemModel
    $model = "$($script:SystemManufacturer) $($script:SystemModel)".Trim()
    $script:HasG635LWCatalogMatch = ($model -match '(?i)G635LW')
    $script:OemBrand = switch -Regex ($script:SystemManufacturer) {
        'HP|Hewlett.?Packard' { 'HP'; break }
        'Lenovo' { 'Lenovo'; break }
        'Dell' { 'Dell'; break }
        'Micro[- ]?Star|Microstar|\bMSI\b' { 'MSI'; break }
        'GIGABYTE|GIGA-BYTE|GIGA BYTE' { 'Gigabyte'; break }
        'ASUS|ASUSTeK' { 'ASUS'; break }
        'ASRock' { 'ASRock'; break }
        'Acer|Gateway|eMachines' { 'Acer'; break }
        'Microsoft' { 'Microsoft Surface'; break }
        'Samsung' { 'Samsung'; break }
        'Huawei|HUAWEI' { 'Huawei'; break }
        'LG Electronics|LG' { 'LG'; break }
        'Panasonic' { 'Panasonic'; break }
        'Dynabook|Toshiba' { 'Dynabook'; break }
        'Fujitsu' { 'Fujitsu'; break }
        'Framework' { 'Framework'; break }
        'Razer' { 'Razer'; break }
        default { 'Other' }
    }
    if($script:OemBrand -eq 'Other'){
        try{
            $baseboard=Get-CimInstance Win32_BaseBoard -ErrorAction Stop | Select-Object -First 1
            $baseboardManufacturer=[string]$baseboard.Manufacturer
            $baseboardBrand=switch -Regex ($baseboardManufacturer){
                'Micro[- ]?Star|Microstar|\bMSI\b' { 'MSI'; break }
                'GIGABYTE|GIGA-BYTE|GIGA BYTE' { 'Gigabyte'; break }
                'ASRock' { 'ASRock'; break }
                default { $null }
            }
            if($baseboardBrand){
                $script:OemBrand=$baseboardBrand
                $script:OemSupportManufacturer=$baseboardManufacturer
                if(-not [string]::IsNullOrWhiteSpace([string]$baseboard.Product) -and ([string]$baseboard.Product -notmatch '(?i)^(Default string|To be filled by O\.E\.M\.|System Product Name|Unknown)$')){
                    $script:OemSupportModel=[string]$baseboard.Product
                }
                Write-Log "System OEM did not resolve to a supported manufacturer; using baseboard manufacturer/model for the matching GIGABYTE/MSI support route: $($script:OemSupportManufacturer) $($script:OemSupportModel)" 'INFO'
            }
        }catch{Write-Log "Baseboard manufacturer fallback could not be queried: $($_.Exception.Message)" 'INFO'}
    }
    try { $script:SystemProductSerial = [string](Get-CimInstance Win32_BIOS -ErrorAction Stop | Select-Object -First 1 -ExpandProperty SerialNumber) } catch { $script:SystemProductSerial = '' }
    if($script:SystemProductSerial -match '(?i)^(unknown|none|default|to be filled|system serial number|0+)$'){ $script:SystemProductSerial = '' }
    Write-Log "Detected system: $model | OEM=$($script:OemBrand) | G635LW catalog match=$($script:HasG635LWCatalogMatch) (catalog match does not control installer access)"
    if($script:SystemModel){ Write-Log "Detected OEM system model: $($script:SystemModel)" }
    if($script:SystemProductSerial){ Write-Log "Detected OEM support serial/service tag for official driver lookup: $($script:SystemProductSerial)" 'INFO' }
    if(-not $script:HasG635LWCatalogMatch){
        Write-Log "Best-effort OEM/component coverage enabled. No make or model is allowlisted; official system-OEM source routes are mapped for supported brands and component-vendor routes are selected from detected hardware. Regional/interactive portals may not expose a direct package, and unknown manufacturers may have no mapped OEM route." 'INFO'
    }
    return $model
}

function Get-OSInfo {
    $cv = Get-ItemProperty 'HKLM:\SOFTWARE\Microsoft\Windows NT\CurrentVersion'
    Write-Log "Detected Windows: $($cv.DisplayVersion) build $($cv.CurrentBuild).$($cv.UBR)"
    [pscustomobject]@{
        DisplayVersion=$cv.DisplayVersion
        Build=$cv.CurrentBuild
        UBR=$cv.UBR
    }
}

function Prepare-RestorePoint {
    Write-Log 'STAGE 03 - Recovery preparation' 'STEP'
    try {
        # Check/enable the Windows System Restore configuration before creating the point.
        $srKey = 'HKLM:\SOFTWARE\Microsoft\Windows NT\CurrentVersion\SystemRestore'
        if (Test-Path $srKey) {
            $disableSR = (Get-ItemProperty -LiteralPath $srKey -Name DisableSR -ErrorAction SilentlyContinue).DisableSR
            $disableConfig = (Get-ItemProperty -LiteralPath $srKey -Name DisableConfig -ErrorAction SilentlyContinue).DisableConfig
            if ($disableSR -eq 1 -or $disableConfig -eq 1) {
                Write-Log 'System Restore is disabled in the local configuration; enabling it for the installer recovery point.' 'WARN'
                New-ItemProperty -LiteralPath $srKey -Name DisableSR -PropertyType DWord -Value 0 -Force | Out-Null
                New-ItemProperty -LiteralPath $srKey -Name DisableConfig -PropertyType DWord -Value 0 -Force | Out-Null
            }
        }

        # Checkpoint-Computer relies on the VSS/Software Shadow Copy Provider stack.
        foreach ($svcName in @('VSS','swprv')) {
            try {
                $svc = Get-Service -Name $svcName -ErrorAction Stop
                if ($svc.StartType -eq 'Disabled') {
                    Set-Service -Name $svcName -StartupType Manual -ErrorAction Stop
                    Write-Log "$svcName service was disabled; changed startup type to Manual." 'WARN'
                }
                if ($svc.Status -ne 'Running') {
                    Start-Service -Name $svcName -ErrorAction Stop
                    Write-Log "$svcName service started for restore-point creation." 'OK'
                }
            } catch {
                Write-Log "Could not prepare ${svcName}: $($_.Exception.Message)" 'WARN'
            }
        }

        try {
            Enable-ComputerRestore -Drive 'C:\' -ErrorAction Stop
            Write-Log 'System Restore is enabled for C:\.' 'OK'
        } catch {
            Write-Log "Enable-ComputerRestore did not complete: $($_.Exception.Message)" 'WARN'
        }

        $rp = Get-CimInstance -Namespace root/default -ClassName SystemRestore -ErrorAction Stop |
            Sort-Object CreationTime -Descending | Select-Object -First 1
        if ($rp) {
            try {
                $dt = [Management.ManagementDateTimeConverter]::ToDateTime($rp.CreationTime)
                if ((Get-Date) - $dt -lt [TimeSpan]::FromHours(24)) {
                    Write-Log "A restore point already exists from $dt; Windows will not create another within 24 hours." 'OK'
                    return
                }
            } catch {}
        }

        Checkpoint-Computer -Description 'ROG G635LW Installer v59' -RestorePointType MODIFY_SETTINGS -ErrorAction Stop
        Write-Log 'Restore point created successfully.' 'OK'
    } catch {
        Write-Log "Restore point was not created: $($_.Exception.Message). Continuing without aborting the installer." 'WARN'
    }
}





function Prepare-Resume {
    Write-Log 'STAGE 05 - Resume/reboot preparation (no package download/install)' 'STEP'
    Write-Log 'Main driver and software installation is intentionally deferred until after STAGE 06.' 'OK'
}

function Get-HardwareInventory {
    param([string]$Label='STAGE 06 - Hardware detection')
    Write-Log $Label 'STEP'

    $devices = @(Get-CimInstance Win32_PnPEntity | Where-Object {$_.Present -eq $true})

    # Capture the device's real hardware-ID list once per full inventory. This is the
    # association source used later for every ASUS driver package and
    # driver, rather than relying only on friendly device names.
    if(Get-Command Get-PnpDeviceProperty -ErrorAction SilentlyContinue){
        foreach($d in $devices){
            try{
                $hp=Get-PnpDeviceProperty -InstanceId ([string]$d.PNPDeviceID) -KeyName 'DEVPKEY_Device_HardwareIds' -ErrorAction SilentlyContinue
                $cp=Get-PnpDeviceProperty -InstanceId ([string]$d.PNPDeviceID) -KeyName 'DEVPKEY_Device_CompatibleIds' -ErrorAction SilentlyContinue
                $ids=@($hp.Data | ForEach-Object {[string]$_} | Where-Object {$_} | Select-Object -Unique)
                $compatible=@($cp.Data | ForEach-Object {[string]$_} | Where-Object {$_} | Select-Object -Unique)
                $d | Add-Member NoteProperty HardwareIds $ids -Force
                $d | Add-Member NoteProperty CompatibleIds $compatible -Force
            }catch{
                $d | Add-Member NoteProperty HardwareIds @() -Force
                $d | Add-Member NoteProperty CompatibleIds @() -Force
            }
        }
    } else {
        foreach($d in $devices){$d | Add-Member NoteProperty HardwareIds @() -Force;$d | Add-Member NoteProperty CompatibleIds @() -Force}
    }

    foreach ($d in $devices | Sort-Object Name) {
        $id=[string]$d.PNPDeviceID
        if ($id -match 'PCI\\VEN_' -or $d.Name -match 'NVIDIA|Intel|Realtek|ASUS|AMD|MediaTek|Killer|Bluetooth|Audio|Ethernet|Network|Display|Storage|Touchpad|Camera|USB|Chipset|Serial|HID') {
            $cm=[int]$d.ConfigManagerErrorCode
            $status=if($cm -eq 0){'OK (CM_PROB_NONE)'}else{"PROBLEM (code $cm)"}
            Write-Log ("HW: {0} | {1} | Driver {2} | PnP Status {3}" -f $d.Name,$d.Manufacturer,$d.DriverVersion,$status)
        }
    }

    $bad=@($devices | Where-Object {$_.ConfigManagerErrorCode -and $_.ConfigManagerErrorCode -ne 0})
    if ($bad.Count) {
        Write-Log "PnP configuration errors detected: $($bad.Count). Only non-zero ConfigManagerErrorCode values are counted as problems." 'WARN'
    } else {
        Write-Log 'No PnP device configuration errors detected. CM_PROB_NONE/0 is the normal healthy status and is not an error.' 'OK'
    }

    # v44 USB inventory: explicitly enumerate and classify every present USB device from the
    # authoritative STAGE 06 set. This includes USB audio/sound boxes, mice/keyboards/controllers,
    # phones (MTP/PTP/ADB/Fastboot-style interfaces), serial devices and composite peripherals.
    $usb=@($devices | Where-Object { [string]$_.PNPDeviceID -match '(?i)^USB\\VID_[0-9A-F]{4}&PID_[0-9A-F]{4}' })
    Write-Log "STAGE 06 USB baseline: detected $($usb.Count) present USB VID/PID device instance(s)." 'OK'
    foreach($u in $usb){
        $vidPid=[regex]::Match([string]$u.PNPDeviceID,'(?i)^USB\\VID_[0-9A-F]{4}&PID_[0-9A-F]{4}').Value
        $vendor=Get-HardwareVendor -Device $u
        $family=Get-DeviceComponentFamily -Device $u
        $allUsbIds=@(Get-DeviceHardwareIds -Device $u)
        $compatibleUsbIds=@($u.CompatibleIds)
        Write-Log "USB HW: $($u.Name) | Manufacturer=$($u.Manufacturer) | Vendor=$vendor | Family=$family | VID/PID=$vidPid | PNP=$($u.PNPDeviceID) | HardwareIDs=[$($allUsbIds -join '; ')] | CompatibleIDs=[$($compatibleUsbIds -join '; ')] | Driver=$($u.DriverVersion) | CM=$($u.ConfigManagerErrorCode)" 'INFO'
    }

    return $devices
}


function Initialize-MicrosoftStoreForCurrentUser {
    if($script:MicrosoftStorePrepared){ return $true }

    # Microsoft documents re-registering the existing Store package as the supported
    # recovery path when Microsoft Store exists on disk but is not registered for the
    # current user. Do not uninstall Store, do not modify DNS, and do not download a
    # third-party Store package.
    if([string]$env:USERNAME -eq 'SYSTEM'){
        Write-Log 'Microsoft Store preparation is deferred because this invocation is running as SYSTEM. Store applications require the interactive user context; the driver/package checkpoint remains authoritative.' 'WARN'
        return $false
    }

    Write-Log 'STAGE 07 - Checking Microsoft Store registration before Microsoft Store packages.' 'STEP'
    $storeFamily='Microsoft.WindowsStore_8wekyb3d8bbwe'
    $found=$false
    $registered=$false
    try {
        $current=@(Get-AppxPackage -Name 'Microsoft.WindowsStore' -ErrorAction SilentlyContinue)
        if($current.Count -gt 0){
            # Get-AppxPackage without -AllUsers enumerates packages registered for the
            # current interactive user. If it returns Microsoft.WindowsStore, it is already
            # registered. Do NOT call Add-AppxPackage -Register here: doing so while the
            # Store UI is open can produce ERROR_PACKAGE_IN_USE and is unnecessary.
            $found=$true
            $registered=$true
            Write-Log 'Microsoft Store is already registered for the current interactive user; no Store re-registration is required.' 'OK'
        }

        if(-not $found){
            $all=@(Get-AppxPackage -AllUsers -Name 'Microsoft.WindowsStore' -ErrorAction SilentlyContinue)
            if($all.Count -gt 0){
                $found=$true
                try {
                    Add-AppxPackage -RegisterByFamilyName -MainPackage $storeFamily -ErrorAction Stop
                    Write-Log 'Microsoft Store exists on the machine but was not registered for the current user; registered it by package family name.' 'OK'
                    $registered=$true
                } catch {
                    Write-Log "Microsoft Store family-name registration failed: $($_.Exception.Message)" 'WARN'
                    foreach($pkg in $all){
                        $manifest=Join-Path ([string]$pkg.InstallLocation) 'AppxManifest.xml'
                        if(Test-Path -LiteralPath $manifest){
                            try {
                                Add-AppxPackage -Path $manifest -Register -DisableDevelopmentMode -ErrorAction Stop
                                Write-Log "Microsoft Store registered from existing staged manifest: $manifest" 'OK'
                                $registered=$true
                            } catch { Write-Log "Microsoft Store staged-manifest registration failed: $($_.Exception.Message)" 'WARN' }
                        }
                    }
                }
            }
        }

        # Do not re-register Microsoft.StorePurchaseApp when the Store is already healthy.
        # Store/Purchase-App package mutations while the Store UI is open can fail with
        # ERROR_PACKAGE_IN_USE. If Store was actually repaired above, refresh the existing
        # Purchase App registration only after the repair.
        if($found -and -not $registered){
            $purchase=@(Get-AppxPackage -AllUsers -Name 'Microsoft.StorePurchaseApp' -ErrorAction SilentlyContinue)
            foreach($pkg in $purchase){
                $manifest=Join-Path ([string]$pkg.InstallLocation) 'AppxManifest.xml'
                if(Test-Path -LiteralPath $manifest){
                    try { Add-AppxPackage -Path $manifest -Register -DisableDevelopmentMode -ErrorAction Stop; Write-Log 'Microsoft Store Purchase App registration refreshed after Store repair.' 'OK' } catch { Write-Log "Store Purchase App registration could not be refreshed: $($_.Exception.Message)" 'WARN' }
                }
            }
        }
    } catch {
        Write-Log "Microsoft Store readiness check failed: $($_.Exception.Message)" 'WARN'
    }

    if(-not $found){
        Write-Log 'Microsoft.WindowsStore is not present in the local AppX package inventory. No unsupported third-party Store package will be downloaded by this installer; Microsoft Store companion packages will remain deferred.' 'WARN'
        $script:MicrosoftStorePrepared=$false
        return $false
    }

    # Do not launch wsreset.exe automatically. It can open Microsoft Store while WinGet is
    # trying to deploy an MSIX/AppX package, which can lock Microsoft.WindowsStore and cause
    # ERROR_PACKAGE_IN_USE. Store cache reset remains a manual recovery option.
    Write-Log 'Microsoft Store preparation complete; no automatic Store UI/cache reset will be launched before WinGet Store deployment.' 'INFO'

    $script:MicrosoftStorePrepared=$true
    return $true
}

function Invoke-WingetMsStoreInstall {
    param(
        [Parameter(Mandatory)][string]$WingetPath,
        [Parameter(Mandatory)][string]$PackageId,
        [switch]$Exact,
        [switch]$Silent,
        [switch]$Interactive,
        [int]$TimeoutSeconds = 180
    )

    if($script:UnattendedRestartViolation){Write-Log "[$PackageId] WinGet Store transaction blocked because an earlier installer violated restart suppression." 'ERROR';return [pscustomobject]@{ExitCode=1603;UsedCertificateBypass=$false}}

    # Microsoft Store AppX/MSIX transactions are deliberately non-interactive and
    # bounded. WinGet output is captured so a transient 0x8A15005E certificate
    # diagnostic from the first attempt cannot paint the installer console red when
    # the temporary certificate-pinning retry succeeds.
    $certError = -1978335138 # 0x8A15005E
    $timeoutCode = 1460      # ERROR_TIMEOUT
    $args = @('install','--id',$PackageId)
    if($Exact){ $args += '--exact' }
    $args += @('--source','msstore','--accept-package-agreements','--accept-source-agreements','--nowarn')
    $args += '--silent','--disable-interactivity','--scope','user'

    if($Interactive){
        Write-Log "[$PackageId] An interactive Store install was requested by the caller; WinGet deployment itself remains non-interactive. The installed application is opened separately for settings." 'INFO'
    }

    $run = {
        param($a)
        $token=[guid]::NewGuid().ToString('N')
        $stdoutFile=Join-Path $env:TEMP ("ROG-G635LW-WinGet-Stdout-$token.log")
        $stderrFile=Join-Path $env:TEMP ("ROG-G635LW-WinGet-Stderr-$token.log")
        try {
            $p=Start-Process -FilePath $WingetPath -ArgumentList $a -PassThru -NoNewWindow `
                -RedirectStandardOutput $stdoutFile -RedirectStandardError $stderrFile
            if(-not $p.WaitForExit([Math]::Max(1,$TimeoutSeconds)*1000)){
                Write-Log "WinGet Store operation exceeded the $TimeoutSeconds-second timeout; terminating WinGet and its child processes." 'WARN'
                try { & taskkill.exe /PID $p.Id /T /F 2>&1 | Out-Null } catch { try { $p.Kill($true) } catch {} }
                return [pscustomobject]@{Code=$timeoutCode;StdOut='';StdErr=''}
            }
            # Wait once more so redirected streams are fully flushed before reading them.
            try { $p.WaitForExit() } catch {}
            $so='';$se=''
            try { if(Test-Path -LiteralPath $stdoutFile){$so=Get-Content -LiteralPath $stdoutFile -Raw -ErrorAction SilentlyContinue} } catch {}
            try { if(Test-Path -LiteralPath $stderrFile){$se=Get-Content -LiteralPath $stderrFile -Raw -ErrorAction SilentlyContinue} } catch {}
            return [pscustomobject]@{Code=[int]$p.ExitCode;StdOut=[string]$so;StdErr=[string]$se}
        } finally {
            foreach($f in @($stdoutFile,$stderrFile)){
                if(Test-Path -LiteralPath $f){
                    try { Remove-Item -LiteralPath $f -Force -ErrorAction SilentlyContinue } catch {}
                }
            }
        }
    }

    Write-Log "[$PackageId] WinGet Microsoft Store transaction starting." 'INFO'
    $first=& $run $args
    $code=[int]$first.Code

    if($code -ne $certError){
        if($code -eq 1641){$script:UnattendedRestartViolation=$true;Write-Log "[$PackageId] CRITICAL: WinGet reported that a restart was initiated despite restart permission being omitted. No later installer will be launched." 'ERROR'}
        elseif($code -eq 3010){$script:UnattendedRebootPending=$true;Write-Log "[$PackageId] WinGet reports that a restart is required. It is deferred; the script will not restart Windows." 'WARN'}
        if($code -ne 0 -and $code -ne 3010){
            $diag=(([string]$first.StdErr+"`n"+[string]$first.StdOut).Trim() -split "`r?`n" |
                Where-Object { $_.Trim() } | Select-Object -Last 8) -join ' | '
            if($diag){ Write-Log "[$PackageId] WinGet diagnostic: $diag" 'WARN' }
        }
        return [pscustomobject]@{ExitCode=$code;UsedCertificateBypass=$false}
    }

    # 0x8A15005E is specifically a WinGet Microsoft Store certificate-pinning
    # validation failure. Do not emit it as a warning when the supported temporary
    # bypass succeeds. Microsoft documents this policy/setting for environments where
    # Store certificate validation cannot match the expected endpoint certificate.
    Write-Log "[$PackageId] Microsoft Store certificate validation rejected the initial WinGet source connection. Applying the temporary Microsoft Store certificate-pinning retry." 'INFO'

    $previousEnabled=$false
    try {
        $info=@(& $WingetPath --info --disable-interactivity 2>&1 | Out-String)
        if(($info -join '') -match '(?im)BypassCertificatePinningForMicrosoftStore\s+Enabled'){$previousEnabled=$true}
    } catch {}

    $enabled=$false
    $retryCode=$code
    try {
        $setArgs=@('settings','--enable','BypassCertificatePinningForMicrosoftStore','--disable-interactivity')
        $sp=Start-Process -FilePath $WingetPath -ArgumentList $setArgs -Wait -PassThru -NoNewWindow `
            -RedirectStandardOutput (Join-Path $env:TEMP ("ROG-G635LW-WinGet-Settings-$([guid]::NewGuid().ToString('N')).out")) `
            -RedirectStandardError (Join-Path $env:TEMP ("ROG-G635LW-WinGet-Settings-$([guid]::NewGuid().ToString('N')).err"))
        if($sp.ExitCode -eq 0){
            $enabled=$true
            Write-Log "[$PackageId] Temporary Microsoft Store certificate-pinning bypass enabled for this retry." 'INFO'
        } else {
            Write-Log "[$PackageId] Could not enable the temporary Microsoft Store certificate-pinning bypass (exit code $($sp.ExitCode))." 'WARN'
        }

        if($enabled){
            $retry=& $run $args
            $retryCode=[int]$retry.Code
            if($retryCode -eq 0 -or $retryCode -eq 3010){
                Write-Log "[$PackageId] Microsoft Store transaction succeeded after the temporary certificate-pinning retry." 'OK'
            } else {
                $diag=(([string]$retry.StdErr+"`n"+[string]$retry.StdOut).Trim() -split "`r?`n" |
                    Where-Object { $_.Trim() } | Select-Object -Last 8) -join ' | '
                if($diag){ Write-Log "[$PackageId] WinGet Store retry diagnostic: $diag" 'WARN' }
            }
        }
    } finally {
        if($enabled -and -not $previousEnabled){
            try {
                $restoreArgs=@('settings','--disable','BypassCertificatePinningForMicrosoftStore','--disable-interactivity')
                $restoreOut=Join-Path $env:TEMP ("ROG-G635LW-WinGet-Restore-$([guid]::NewGuid().ToString('N')).out")
                $restoreErr=Join-Path $env:TEMP ("ROG-G635LW-WinGet-Restore-$([guid]::NewGuid().ToString('N')).err")
                $rp=Start-Process -FilePath $WingetPath -ArgumentList $restoreArgs -Wait -PassThru -NoNewWindow `
                    -RedirectStandardOutput $restoreOut -RedirectStandardError $restoreErr
                foreach($f in @($restoreOut,$restoreErr)){try{Remove-Item -LiteralPath $f -Force -ErrorAction SilentlyContinue}catch{}}
                if($rp.ExitCode -eq 0){
                    Write-Log "[$PackageId] Microsoft Store certificate-pinning validation restored after the temporary retry." 'OK'
                } else {
                    Write-Log "[$PackageId] WinGet could not restore Microsoft Store certificate-pinning validation (exit code $($rp.ExitCode))." 'ERROR'
                }
            } catch {
                Write-Log "[$PackageId] Exception while restoring Microsoft Store certificate-pinning validation: $($_.Exception.Message)" 'ERROR'
            }
        }
    }
    if($retryCode -eq 1641){$script:UnattendedRestartViolation=$true;Write-Log "[$PackageId] CRITICAL: WinGet reported that a restart was initiated despite restart permission being omitted. No later installer will be launched." 'ERROR'}
    elseif($retryCode -eq 3010){$script:UnattendedRebootPending=$true;Write-Log "[$PackageId] WinGet reports that a restart is required. It is deferred; the script will not restart Windows." 'WARN'}
    return [pscustomobject]@{ExitCode=$retryCode;UsedCertificateBypass=$enabled}
}


function Get-WinGetLatestPackageVersion {
    param([Parameter(Mandatory)][string]$WingetPath,[Parameter(Mandatory)][string]$PackageId,[string]$Source='winget')
    $token=[guid]::NewGuid().ToString('N')
    $stdout=Join-Path $env:TEMP "Phreak-WinGet-Show-$token.out"
    $stderr=Join-Path $env:TEMP "Phreak-WinGet-Show-$token.err"
    try{
        $args=@('show','--id',$PackageId,'--exact','--source',$Source,'--accept-source-agreements','--disable-interactivity')
        $p=Start-Process -FilePath $WingetPath -ArgumentList $args -Wait -PassThru -NoNewWindow -RedirectStandardOutput $stdout -RedirectStandardError $stderr -ErrorAction Stop
        if($p.ExitCode -eq 0){
            $content=''
            if(Test-Path -LiteralPath $stdout){$content+=(Get-Content -LiteralPath $stdout -Raw -ErrorAction SilentlyContinue)}
            if(Test-Path -LiteralPath $stderr){$content+="`n"+(Get-Content -LiteralPath $stderr -Raw -ErrorAction SilentlyContinue)}
            $match=[regex]::Match($content,'(?im)^\s*Version\s*:\s*([0-9][0-9A-Za-z.+_-]*)')
            if($match.Success){return (Get-ArchiveVersionToken -Text $match.Groups[1].Value)}
        }
    }catch{}finally{foreach($file in @($stdout,$stderr)){if(Test-Path -LiteralPath $file){try{Remove-Item -LiteralPath $file -Force -ErrorAction SilentlyContinue}catch{}}}}
    return ''
}

function Invoke-OfflineAwareWinGetDownload {
    param([Parameter(Mandatory)][string]$WingetPath,[Parameter(Mandatory)][string]$PackageId,[Parameter(Mandatory)][string]$CacheDirectory,[Parameter(Mandatory)][string]$Label,[string]$ExpectedVersion='')
    $extensions=@('.exe','.msi','.zip','.msix','.msixbundle','.appx','.appxbundle')
    $requestedVersion=$ExpectedVersion
    if(-not $requestedVersion){$requestedVersion=Get-WinGetLatestPackageVersion -WingetPath $WingetPath -PackageId $PackageId}
    if($requestedVersion){Write-Log "[$Label] WinGet source reports package version $requestedVersion; the offline cache will be matched against that version." 'INFO'}
    else{Write-Log "[$Label] WinGet source version metadata was unavailable; any cached candidate still needs its own recorded/file version." 'INFO'}
    New-Item -ItemType Directory -Force -Path $CacheDirectory|Out-Null
    $root=[string]$script:DownloadRoot
    $oneTimeText="$Label $PackageId"
    $oneTimeRecord=Get-OneTimeAppCacheRecord -Text $oneTimeText
    if($oneTimeRecord -and [bool]$oneTimeRecord.Installed -and -not $script:OverwriteExisting){
        Write-Log "[$Label] AppCache confirms successful installation; WinGet download is skipped." 'OK'
        return [pscustomobject]@{ExitCode=0;Files=@();PrimaryFile=[string]$oneTimeRecord.FilePath;CacheHit=$true;AppCacheInstalled=$true}
    }
    if($oneTimeRecord -and [bool]$oneTimeRecord.Downloaded){
        if(Test-OneTimeAppCacheArtifact -Record $oneTimeRecord){
            Write-Log "[$Label] Reusing the first AppCache-pinned publisher payload '$($oneTimeRecord.FilePath)'; no WinGet download request." 'OK'
            return [pscustomobject]@{ExitCode=0;Files=@((Get-Item -LiteralPath ([string]$oneTimeRecord.FilePath)));PrimaryFile=[string]$oneTimeRecord.FilePath;CacheHit=$true}
        }
        $script:OneTimeAppCacheBlockingFailure=$true
        Write-Log "[$Label] The AppCache-pinned WinGet payload is missing or changed; refusing a replacement download." 'ERROR'
        return [pscustomobject]@{ExitCode=1;Files=@();PrimaryFile=[string]$oneTimeRecord.FilePath;CacheHit=$false;Blocked=$true}
    }
    if($script:OneTimeAppCacheReadError -and (Get-OneTimeAppCacheContext -Text $oneTimeText)){$script:OneTimeAppCacheBlockingFailure=$true;Write-Log "[$Label] AppCache flags are unreadable; blocking a second publisher download." 'ERROR';return [pscustomobject]@{ExitCode=1;Files=@();PrimaryFile='';CacheHit=$false;Blocked=$true}}
    $candidates=@()
    try{
        foreach($row in @(Get-OfflineCacheIndexRows | Where-Object {[string]$_.PackageId -ieq $PackageId})){
            $path=Join-Path $root ([string]$row.RelativePath)
            if(Test-Path -LiteralPath $path -PathType Leaf){$candidates+=,(Get-Item -LiteralPath $path -ErrorAction SilentlyContinue)}
        }
        $labelRegex=[regex]::Escape($Label)
        $candidates+=@(Get-ChildItem -LiteralPath $root -Recurse -File -ErrorAction SilentlyContinue | Where-Object {
            $_.Extension -in $extensions -and ($_.FullName -match [regex]::Escape($PackageId) -or $_.FullName -match $labelRegex)
        })
        $candidates+=@(Get-ChildItem -LiteralPath $CacheDirectory -Recurse -File -ErrorAction SilentlyContinue | Where-Object {$_.Extension -in $extensions})
    }catch{}
    $seen=@{};$usable=@()
    foreach($candidate in $candidates){
        if(-not $candidate -or $candidate.Length -le 0 -or $seen.ContainsKey($candidate.FullName)){continue}
        $seen[$candidate.FullName]=$true
        $actual=Get-OfflineArchiveFileVersion -Path $candidate.FullName
        $row=@(Get-OfflineCacheIndexRows | Where-Object {[string]$_.RelativePath -ieq $candidate.FullName.Substring([IO.Path]::GetFullPath($root).TrimEnd('\').Length).TrimStart('\')} | Select-Object -Last 1)
        $recordVersion=if($row.Count -gt 0){[string]$row[0].Version}else{''}
        if($requestedVersion){
            $v=if($actual){$actual}else{$recordVersion}
            if(-not $v){continue}
            $en=($requestedVersion -replace '[^0-9.]','').TrimEnd('.')
            $vn=($v -replace '[^0-9.]','').TrimEnd('.')
            if($vn -ne $en -and -not $vn.StartsWith($en+'.',[StringComparison]::Ordinal)){continue}
        }elseif(-not $actual -and -not $recordVersion -and $candidate.DirectoryName -notlike "$CacheDirectory*"){
            continue
        }
        $usable+=,$candidate
    }
    $hit=@($usable | Sort-Object -Property @{Expression={$_.DirectoryName -like "$CacheDirectory*"};Descending=$true},@{Expression={$_.LastWriteTime};Descending=$true} | Select-Object -First 1)
    if($hit.Count -gt 0){
        $source=$hit[0]
        if(-not $source.FullName.StartsWith([IO.Path]::GetFullPath($CacheDirectory).TrimEnd('\')+'\',[StringComparison]::OrdinalIgnoreCase)){
            $destination=Join-Path $CacheDirectory $source.Name
            if(-not(Test-Path -LiteralPath $destination) -or (Get-FileHash -LiteralPath $destination -Algorithm SHA256).Hash -ne (Get-FileHash -LiteralPath $source.FullName -Algorithm SHA256).Hash){Copy-Item -LiteralPath $source.FullName -Destination $destination -Force -ErrorAction Stop}
            $source=Get-Item -LiteralPath $destination
        }
        $version=$requestedVersion;if(-not $version){$version=Get-OfflineArchiveFileVersion -Path $source.FullName}
        Update-OfflineCacheIndex -Uri "winget:$PackageId" -Destination $source.FullName -Label $Label -ExpectedVersion $version -PackageId $PackageId
        [void](Set-OneTimeAppCacheState -Text $oneTimeText -Path $source.FullName -Uri "winget:$PackageId" -Version $version -Downloaded)
        Write-Log "[$Label] Reused WinGet installer from portable cache: $($source.FullName) (version=$version). No WinGet download request was made." 'OK'
        return [pscustomobject]@{ExitCode=0;Files=@($source);PrimaryFile=$source.FullName;CacheHit=$true}
    }
    if(Test-Path -LiteralPath (Join-Path $root 'ALL-CONTENT-DOWNLOAD-COMPLETE.json')){
        Write-Log "[$Label] WinGet download blocked because the global download phase is already complete and no matching offline installer exists." 'ERROR'
        return [pscustomobject]@{ExitCode=1;Files=@();PrimaryFile='';CacheHit=$false;Blocked=$true}
    }
    $args=@('download','--id',$PackageId,'--exact','--source','winget','--accept-package-agreements','--accept-source-agreements','--download-directory',"`"$CacheDirectory`"")
    $process=Start-Process -FilePath $WingetPath -ArgumentList $args -Wait -PassThru -NoNewWindow -ErrorAction SilentlyContinue
    $downloaded=@(Get-ChildItem -LiteralPath $CacheDirectory -Recurse -File -ErrorAction SilentlyContinue | Where-Object {$_.Extension -in $extensions -and $_.Length -gt 0})
    foreach($file in $downloaded){
        $version=$requestedVersion;if(-not $version){$version=Get-OfflineArchiveFileVersion -Path $file.FullName}
        Update-OfflineCacheIndex -Uri "winget:$PackageId" -Destination $file.FullName -Label $Label -ExpectedVersion $version -PackageId $PackageId
        Register-GlobalDownloadResult -Uri "winget:$PackageId" -Destination $file.FullName -Label $Label -Succeeded $true
    }
    if($downloaded.Count -gt 0){$primary=$downloaded|Select-Object -First 1;$primaryVersion=$requestedVersion;if(-not $primaryVersion){$primaryVersion=Get-OfflineArchiveFileVersion -Path $primary.FullName};[void](Set-OneTimeAppCacheState -Text $oneTimeText -Path $primary.FullName -Uri "winget:$PackageId" -Version $primaryVersion -Downloaded)}
    $code=if($null -ne $process){[int]$process.ExitCode}else{1}
    if($downloaded.Count -eq 0 -and $code -eq 0){$code=1}
    return [pscustomobject]@{ExitCode=$code;Files=$downloaded;PrimaryFile=if($downloaded.Count -gt 0){$downloaded[0].FullName}else{''};CacheHit=$false}
}

function Save-StorePackageToOfflineCache {
    param([Parameter(Mandatory)][string]$WingetPath,[Parameter(Mandatory)][string]$PackageId,[Parameter(Mandatory)][string]$CacheDirectory,[Parameter(Mandatory)][string]$Label,[string]$NamePattern='')
    $extensions=@('.msix','.msixbundle','.appx','.appxbundle')
    New-Item -ItemType Directory -Force -Path $CacheDirectory|Out-Null
    $expectedVersion=Get-WinGetLatestPackageVersion -WingetPath $WingetPath -PackageId $PackageId -Source 'msstore'
    if($expectedVersion){Write-Log "[$Label] Microsoft Store reports package version $expectedVersion; the portable cache will be checked against it." 'INFO'}
    else{Write-Log "[$Label] Microsoft Store version metadata was unavailable; a non-empty local AppX/MSIX payload can still be reused." 'INFO'}

    $cached=@(Get-ChildItem -LiteralPath $CacheDirectory -Recurse -File -ErrorAction SilentlyContinue | Where-Object {$_.Extension -in $extensions -and $_.Length -gt 0})
    if($cached.Count -gt 0){
        $matchingMain=@();$identityCandidates=@();$identityMain=@()
        foreach($file in $cached){
            $version=Get-OfflineArchiveFileVersion -Path $file.FullName
            $identity=Get-OfflineStorePackageIdentityName -Path $file.FullName
            $identityMatch=($NamePattern -and $identity -match $NamePattern)
            if($identityMatch){$identityCandidates+=,$file}
            $versionMatch=(-not $expectedVersion)
            if($expectedVersion -and $version){
                $expectedNorm=($expectedVersion -replace '[^0-9.]','').TrimEnd('.')
                $actualNorm=($version -replace '[^0-9.]','').TrimEnd('.')
                $versionMatch=($actualNorm -eq $expectedNorm -or $actualNorm.StartsWith($expectedNorm+'.',[StringComparison]::Ordinal))
            }
            if($versionMatch){$matchingMain+=,$file;if($identityMatch){$identityMain+=,$file}}
        }
        if($NamePattern -and $identityCandidates.Count -gt 0){$matchingMain=$identityMain}
        if($matchingMain.Count -gt 0){
            $payloadDirectory=[string]$matchingMain[0].DirectoryName
            $matching=@(Get-ChildItem -LiteralPath $payloadDirectory -File -ErrorAction SilentlyContinue | Where-Object {$_.Extension -in $extensions -and $_.Length -gt 0})
            foreach($file in $matching){
                $version=Get-OfflineArchiveFileVersion -Path $file.FullName
                Update-OfflineCacheIndex -Uri "msstore:$PackageId" -Destination $file.FullName -Label $Label -ExpectedVersion $version -PackageId $PackageId
            }
            Write-Log "[$Label] Reused $($matching.Count) Microsoft Store package file(s) from the portable archive; no package download was requested." 'OK'
            return [pscustomobject]@{Succeeded=$true;Files=$matching;Directory=$payloadDirectory;Version=$expectedVersion;CacheHit=$true}
        }
        Write-Log "[$Label] Existing Store payloads do not match the current Store version ($expectedVersion); keeping them and requesting the current payload into the portable archive." 'INFO'
    }

    $downloadDirectory=if($expectedVersion){Join-Path $CacheDirectory ("StoreVersion-{0}" -f $expectedVersion)}else{Join-Path $CacheDirectory 'Current-Store-Payload'}
    New-Item -ItemType Directory -Force -Path $downloadDirectory|Out-Null
    $stdout=Join-Path $env:TEMP ("Phreak-Store-Download-{0}.out" -f [guid]::NewGuid().ToString('N'))
    $stderr=Join-Path $env:TEMP ("Phreak-Store-Download-{0}.err" -f [guid]::NewGuid().ToString('N'))
    $quotedDirectory='"{0}"' -f $downloadDirectory
    $args=@('download','--id',$PackageId,'--exact','--source','msstore','--platform','Windows.Desktop','--skip-license','--accept-package-agreements','--accept-source-agreements','--disable-interactivity','--download-directory',$quotedDirectory)
    $process=$null
    try{
        Write-Log "[$Label] Attempting to cache the Microsoft Store payload and dependencies in $downloadDirectory. Store offline-license acquisition is skipped; the signed-in account may still be required to install/use it." 'STEP'
        $process=Start-Process -FilePath $WingetPath -ArgumentList $args -PassThru -NoNewWindow -RedirectStandardOutput $stdout -RedirectStandardError $stderr -ErrorAction Stop
        if(-not $process.WaitForExit(300000)){
            Write-Log "[$Label] Microsoft Store payload download exceeded five minutes; stopping WinGet. Any complete files already written remain in the portable archive." 'WARN'
            try{& taskkill.exe /PID $process.Id /T /F 2>&1|Out-Null}catch{try{$process.Kill($true)}catch{}}
            return [pscustomobject]@{Succeeded=$false;Files=@();Directory=$downloadDirectory;Version=$expectedVersion;CacheHit=$false;TimedOut=$true}
        }
        try{$process.WaitForExit()}catch{}
        $files=@(Get-ChildItem -LiteralPath $downloadDirectory -Recurse -File -ErrorAction SilentlyContinue | Where-Object {$_.Extension -in $extensions -and $_.Length -gt 0})
        $matchingMain=@();$identityCandidates=@();$identityMain=@()
        foreach($file in $files){
            $version=Get-OfflineArchiveFileVersion -Path $file.FullName
            $identity=Get-OfflineStorePackageIdentityName -Path $file.FullName
            $identityMatch=($NamePattern -and $identity -match $NamePattern)
            if($identityMatch){$identityCandidates+=,$file}
            $versionMatch=(-not $expectedVersion)
            if($expectedVersion -and $version){
                $expectedNorm=($expectedVersion -replace '[^0-9.]','').TrimEnd('.')
                $actualNorm=($version -replace '[^0-9.]','').TrimEnd('.')
                $versionMatch=($actualNorm -eq $expectedNorm -or $actualNorm.StartsWith($expectedNorm+'.',[StringComparison]::Ordinal))
            }
            if($versionMatch){$matchingMain+=,$file;if($identityMatch){$identityMain+=,$file}}
        }
        if($NamePattern -and $identityCandidates.Count -gt 0){$matchingMain=$identityMain}
        $usable=@()
        if($matchingMain.Count -gt 0){
            $payloadDirectory=[string]$matchingMain[0].DirectoryName
            $usable=@(Get-ChildItem -LiteralPath $payloadDirectory -File -ErrorAction SilentlyContinue | Where-Object {$_.Extension -in $extensions -and $_.Length -gt 0})
        }
        foreach($file in $usable){
            $version=Get-OfflineArchiveFileVersion -Path $file.FullName
            Update-OfflineCacheIndex -Uri "msstore:$PackageId" -Destination $file.FullName -Label $Label -ExpectedVersion $version -PackageId $PackageId
            Register-GlobalDownloadResult -Uri "msstore:$PackageId" -Destination $file.FullName -Label $Label -Succeeded $true
        }
        $code=[int]$process.ExitCode
        if($usable.Count -gt 0){
            Write-Log "[$Label] Cached $($usable.Count) Microsoft Store package/dependency file(s) in the portable archive. Offline license was not downloaded." 'OK'
            return [pscustomobject]@{Succeeded=$true;Files=$usable;Directory=$payloadDirectory;Version=$expectedVersion;CacheHit=$false;ExitCode=$code}
        }
        $details=''
        try{if(Test-Path -LiteralPath $stderr){$details=(Get-Content -LiteralPath $stderr -Raw -ErrorAction SilentlyContinue).Trim()}}catch{}
        Write-Log "[$Label] WinGet could not cache a Store AppX/MSIX payload (exit code $code). The normal signed-in Store install may still work. $details" 'INFO'
        return [pscustomobject]@{Succeeded=$false;Files=@();Directory=$downloadDirectory;Version=$expectedVersion;CacheHit=$false;ExitCode=$code}
    }catch{
        Write-Log "[$Label] Store payload caching failed; the account-based Store install remains available: $($_.Exception.Message)" 'INFO'
        return [pscustomobject]@{Succeeded=$false;Files=@();Directory=$downloadDirectory;Version=$expectedVersion;CacheHit=$false}
    }finally{
        foreach($file in @($stdout,$stderr)){if(Test-Path -LiteralPath $file){try{Remove-Item -LiteralPath $file -Force -ErrorAction SilentlyContinue}catch{}}}
    }
}

function Install-DownloadedStorePayload {
    param([Parameter(Mandatory)][string]$Directory,[Parameter(Mandatory)][string]$NamePattern,[string]$ExpectedVersion='')
    $files=@(Get-ChildItem -LiteralPath $Directory -Recurse -File -ErrorAction SilentlyContinue | Where-Object {$_.Extension -in '.msix','.msixbundle','.appx','.appxbundle'})
    if($files.Count -eq 0){return $false}
    $ranked=@($files | ForEach-Object {
        $versionText=Get-OfflineArchiveFileVersion -Path $_.FullName
        $version=[version]'0.0'
        try{if($versionText){$version=[version]$versionText}}catch{}
        $identity=Get-OfflineStorePackageIdentityName -Path $_.FullName
        [pscustomobject]@{File=$_;Version=$version;VersionText=$versionText;IdentityName=$identity}
    })
    $identityMatches=@($ranked | Where-Object {[string]$_.IdentityName -match $NamePattern})
    if($identityMatches.Count -gt 0){$ranked=$identityMatches}
    if($ExpectedVersion){
        $expectedNorm=($ExpectedVersion -replace '[^0-9.]','').TrimEnd('.')
        $versionMatches=@($ranked | Where-Object {
            $actualNorm=([string]$_.VersionText -replace '[^0-9.]','').TrimEnd('.')
            ($actualNorm -eq $expectedNorm -or $actualNorm.StartsWith($expectedNorm+'.',[StringComparison]::Ordinal))
        })
        if($versionMatches.Count -eq 0){Write-Log "[Store] No local AppX/MSIX payload in $Directory matches requested version $ExpectedVersion; refusing to deploy a stale cached package." 'WARN';return $false}
        $pkg=($versionMatches | Sort-Object -Property @{Expression={$_.File.Length};Descending=$true} | Select-Object -First 1).File
    }else{
        $pkg=($ranked | Sort-Object -Property @{Expression='Version';Descending=$true},@{Expression={$_.File.Length};Descending=$true} | Select-Object -First 1).File
    }
    $installedMatches=@(Get-AppxPackage -AllUsers -ErrorAction SilentlyContinue|Where-Object{"$($_.Name) $($_.PackageFamilyName) $($_.PackageFullName)" -match $NamePattern})
    foreach($installedPackage in $installedMatches){
        try{$installedVersion=[version]$installedPackage.Version;$payloadVersion=Get-OfflineArchiveFileVersion -Path $pkg.FullName;if($payloadVersion -and $installedVersion -ge [version]$payloadVersion){Write-Log "[Store] Local package $payloadVersion is not newer than installed AppX version $installedVersion for '$NamePattern'; keeping the installed version." 'OK';return $true}}catch{}
    }
    $deps=@($files | Where-Object {
        $identity=Get-OfflineStorePackageIdentityName -Path $_.FullName
        $_.FullName -ne $pkg.FullName -and (-not $identity -or $identity -notmatch $NamePattern)
    })
    try{
        Write-Log "[Store] Installing downloaded local payload $($pkg.FullName) for '$NamePattern'. No network download is permitted during the installation phase." 'STEP'
        if($script:UPnPDevicesInstall){Set-PnPInstallCheckpointCurrent -Status 'InstallingStorePackage' -Label $NamePattern -Path $pkg.FullName -SourceArchivePath $pkg.FullName -Version ([string]$pkg.Version);if($script:PnPInstallCheckpointWriteFailure){return $false}}
        if($deps.Count -gt 0){Add-AppxPackage -Path $pkg.FullName -DependencyPath @($deps.FullName) -ErrorAction Stop}else{Add-AppxPackage -Path $pkg.FullName -ErrorAction Stop}
        Start-Sleep -Seconds 3
        $found=@(Get-AppxPackage -AllUsers -ErrorAction SilentlyContinue | Where-Object {"$($_.Name) $($_.PackageFamilyName) $($_.PackageFullName)" -match $NamePattern})
        if($found.Count -gt 0 -and $script:UPnPDevicesInstall){$checkpointResult=Register-PnPInstallCompletion -Label $NamePattern -Path $pkg.FullName -SourceArchivePath $pkg.FullName -Version ([string]$pkg.Version) -ExitCode 0;if($checkpointResult.BatchRebootRequired){[void](Invoke-PnPBatchRestart)}}
        return ($found.Count -gt 0)
    }catch{Write-Log "[Store] Local AppX/MSIX installation failed for '$NamePattern': $($_.Exception.Message)" 'WARN';return $false}
}

function Install-MyASUS {
    Write-Log 'FINAL ASUS SOFTWARE GATE - MyASUS Store companion (best-effort; never blocks driver/OEM completion)' 'STEP'
    $id='9N7R5S6B0ZZH'
    $localMyAsusDir=Join-Path $DownloadRoot '04 Final ASUS Armoury Crate and Aura\MyASUS Store Download'
    if($script:DownloadAllContentMode){
        if($script:UPnPDevicesInstall){
            $storeWinget=Get-Command winget.exe -ErrorAction SilentlyContinue
            if($storeWinget){[void](Save-StorePackageToOfflineCache -WingetPath $storeWinget.Source -PackageId $id -CacheDirectory $localMyAsusDir -Label 'MyASUS' -NamePattern '(?i)MyASUS|9N7R5S6B0ZZH')}
            else{Write-Log '[MyASUS] WinGet is unavailable; no offline Store payload can be staged. The optional Store companion will be skipped in PnP-only mode.' 'INFO'}
            Write-Log '[MyASUS] PnP-only download pass has finished caching attempts; no Store installation is launched during the archive phase.' 'INFO'
            return $true
        }
        Write-Log '[MyASUS] Store installation is deferred until the installation phase; this does not block the global download phase.' 'INFO'
        return $true
    }
    $app=[pscustomobject]@{Name='MyASUS';Id=$id;Patterns='MyASUS|9N7R5S6B0ZZH'}
    if(Test-StoreCompanionInstalled -App $app){
        Write-Log '[MyASUS] Already installed; skipping Store deployment and application launch.' 'OK'
        return $true
    }
    if(Install-DownloadedStorePayload -Directory $localMyAsusDir -NamePattern '(?i)MyASUS|9N7R5S6B0ZZH'){
        Write-Log '[MyASUS] Installed from the previously downloaded local Store payload; no Store link or application launch is required.' 'OK'
        return $true
    }
    if($script:UPnPDevicesInstall){Write-Log '[MyASUS] No usable offline AppX/MSIX payload is present. Skipping the online Store install transaction in PnP-only mode.' 'INFO';return $true}
    $winget=Get-Command winget.exe -ErrorAction SilentlyContinue
    if(-not $winget){ Write-Log '[MyASUS] WinGet is unavailable. Skipping this optional Store companion and continuing with Armoury Crate/Aura.' 'WARN'; return $true }
    if(-not (Initialize-MicrosoftStoreForCurrentUser)){ Write-Log '[MyASUS] Microsoft Store is not ready for this user. Skipping this optional Store companion; the ASUS executable stage will continue.' 'WARN'; return $true }
    try {
        Write-Log "[MyASUS] One bounded silent attempt using the official msstore source (Product ID $id). The app will not be launched." 'STEP'
        $result=Invoke-WingetMsStoreInstall -WingetPath $winget.Source -PackageId $id -Exact -Silent -TimeoutSeconds 90
        $code=[int]$result.ExitCode
        Start-Sleep -Seconds 3
        if(Test-StoreCompanionInstalled -App $app){ Write-Log "[MyASUS] AppX package is present after WinGet exit code $code. No UI will be opened." 'OK' }
        else{ Write-Log "[MyASUS] WinGet returned $code but AppX registration is not verifiable. Recording this optional companion as deferred and continuing." 'WARN' }
    } catch { Write-Log "[MyASUS] Optional Store transaction failed: $($_.Exception.Message). Continuing with the ASUS executable stage." 'WARN' }
    return $true
}

function Get-PnpSnapshot {
    @(Get-CimInstance Win32_PnPEntity | Where-Object {$_.Present -eq $true} |
        Select-Object Name,Manufacturer,PNPDeviceID,DriverVersion,ConfigManagerErrorCode)
}

function Find-AsusDownloadObjects {
    param($Node)

    $found = New-Object System.Collections.Generic.List[object]

    function Normalize-AsusUrl {
        param([string]$Value)
        if (-not $Value) { return $null }
        $u=$Value.Trim().Trim([char]34,[char]39)
        if ($u -match '^//') { return 'https:' + $u }
        if ($u -match '^https?://') { return $u }
        return $null
    }

    function LooksLikeInstallerUrl {
        param([string]$Url)
        if (-not $Url) { return $false }
        return ($Url -match '(?i)\.(exe|msi|zip|cab)(?:\?|$)')
    }

    function Walk {
        param($N,$ContextTitle='',$ContextVersion='',$ContextDate='',$ContextHash='',$ContextRaw=$null)
        if ($null -eq $N) { return }

        if ($N -is [System.Collections.IEnumerable] -and $N -isnot [string]) {
            foreach ($item in $N) { Walk $item $ContextTitle $ContextVersion $ContextDate $ContextHash $ContextRaw }
            return
        }

        if ($N -isnot [pscustomobject]) { return }

        $props=@{}
        foreach ($p in $N.PSObject.Properties) { $props[$p.Name]=$p.Value }

        $title=$ContextTitle
        foreach ($key in @('Title','Name','Description','DriverName','PackageName','CategoryName','Category')) {
            if ($props.ContainsKey($key) -and $props[$key] -is [string] -and $props[$key]) { $title=[string]$props[$key]; break }
        }
        $version=$ContextVersion
        foreach ($key in @('Version','version','DriverVersion','PackageVersion')) {
            if ($props.ContainsKey($key) -and $props[$key]) { $version=[string]$props[$key]; break }
        }
        $date=$ContextDate
        foreach ($key in @('ReleaseDate','Date','releaseDate')) {
            if ($props.ContainsKey($key) -and $props[$key]) { $date=[string]$props[$key]; break }
        }
        $hash=$ContextHash
        foreach ($key in @('SHA256','Sha256','Sha-256','Hash','FileHash')) {
            if ($props.ContainsKey($key) -and $props[$key]) { $hash=[string]$props[$key]; break }
        }

        $rawForPackage=$N
        if ($ContextRaw) { $rawForPackage=$ContextRaw }

        foreach ($p in $N.PSObject.Properties) {
            if ($p.Value -is [string]) {
                $candidate=Normalize-AsusUrl ([string]$p.Value)
                if ($candidate -and (LooksLikeInstallerUrl $candidate)) {
                    $fileTitle=$title
                    if (-not $fileTitle) { $fileTitle=[IO.Path]::GetFileName(([uri]$candidate).AbsolutePath) }
                    $found.Add([pscustomobject]@{
                        Title=$fileTitle
                        Version=$version
                        ReleaseDate=$date
                        DownloadUrl=$candidate
                        SHA256=$hash
                        Raw=$rawForPackage
                    })
                }
            } elseif ($p.Value -ne $null) {
                Walk $p.Value $title $version $date $hash $rawForPackage
            }
        }
    }

    Walk $Node
    return $found.ToArray()
}

# Force-reconciliation deliberately does NOT delete Windows DriverStore, WindowsApps,
# unrelated applications, or vendor/system files. Existing archive files are reused only
# when their source/version/hash checks pass; invalid/partial downloads are rejected by
# the existing download reconciliation and replaced by a fresh official-source download.
function Initialize-DownloadFolders {
    Write-Log 'STAGE 07 - Initialising persistent Desktop driver/software download folders' 'STEP'
    $desktop=[string]$script:DesktopPath
    if([string]::IsNullOrWhiteSpace($desktop)){$desktop=[Environment]::GetFolderPath('Desktop')}
    if([string]::IsNullOrWhiteSpace($desktop)){$desktop=[System.IO.Path]::Combine([Environment]::GetFolderPath('UserProfile'),'Desktop')}
    $canonical=[System.IO.Path]::Combine($desktop,'possesds-One-Click-Win-Install')
    $script:MasterDownloadRoot=$canonical
    $script:DesktopDownloadRoot=$canonical
    $script:DownloadRoot=$canonical
    New-Item -ItemType Directory -Force -Path $desktop|Out-Null
    New-Item -ItemType Directory -Force -Path $canonical|Out-Null

    # One-time, copy-first migration from prior archive names. Files already in the
    # portable archive are never overwritten; conflicting legacy copies are retained.
    $legacyRoots=@(
        [System.IO.Path]::Combine($TargetUserRoot,'ASUS-G635LW-Installer-Content'),
        [System.IO.Path]::Combine($TargetUserRoot,'Desktop','ASUS-G635LW-Installer-Content'),
        [System.IO.Path]::Combine($desktop,'ASUS-G635LW-Installer-Content'),
        [System.IO.Path]::Combine($TargetUserRoot,'Phreak-Helper-OEM-Content'),
        [System.IO.Path]::Combine($TargetUserRoot,'Desktop','Phreak-Helper-OEM-Content'),
        [System.IO.Path]::Combine($desktop,'Phreak-Helper-OEM-Content')
    ) | Select-Object -Unique
    foreach($legacy in $legacyRoots){
        try{
            if([string]::IsNullOrWhiteSpace($legacy) -or $legacy -ieq $canonical -or -not(Test-Path -LiteralPath $legacy)){continue}
            $legacyItem=Get-Item -LiteralPath $legacy -Force -ErrorAction Stop
            if(-not $legacyItem.PSIsContainer){continue}
            $copied=0;$identical=0;$conflicts=0;$partialFiles=0
            $sourceFiles=@(Get-ChildItem -LiteralPath $legacy -Recurse -File -Force -ErrorAction SilentlyContinue)
            foreach($source in $sourceFiles){
                if($source.Name -match '(?i)\.partial$'){$partialFiles++;continue}
                $relative=$source.FullName.Substring($legacy.TrimEnd('\').Length).TrimStart('\')
                if([string]::IsNullOrWhiteSpace($relative)){continue}
                $target=Join-Path $canonical $relative
                if(-not(Test-Path -LiteralPath $target -PathType Leaf)){
                    New-Item -ItemType Directory -Force -Path (Split-Path $target -Parent)|Out-Null
                    Copy-Item -LiteralPath $source.FullName -Destination $target -ErrorAction Stop
                    $copied++
                }else{
                    $targetItem=Get-Item -LiteralPath $target -ErrorAction Stop
                    if($targetItem.Length -eq $source.Length){
                        $sourceHash=(Get-FileHash -LiteralPath $source.FullName -Algorithm SHA256 -ErrorAction Stop).Hash
                        $targetHash=(Get-FileHash -LiteralPath $target -Algorithm SHA256 -ErrorAction Stop).Hash
                        if($sourceHash -ieq $targetHash){$identical++;continue}
                    }
                    $conflicts++
                }
            }
            if($conflicts -eq 0 -and $partialFiles -eq 0){
                $verified=$true
                foreach($source in $sourceFiles){
                    $relative=$source.FullName.Substring($legacy.TrimEnd('\').Length).TrimStart('\')
                    $target=Join-Path $canonical $relative
                    try{
                        if(-not(Test-Path -LiteralPath $target -PathType Leaf)){$verified=$false;break}
                        if((Get-Item -LiteralPath $target -ErrorAction Stop).Length -ne $source.Length){$verified=$false;break}
                        if((Get-FileHash -LiteralPath $source.FullName -Algorithm SHA256 -ErrorAction Stop).Hash -ine (Get-FileHash -LiteralPath $target -Algorithm SHA256 -ErrorAction Stop).Hash){$verified=$false;break}
                    }catch{$verified=$false;break}
                }
                if($verified -and (($legacyItem.Attributes -band [IO.FileAttributes]::ReparsePoint) -eq 0)){
                    $linkedFiles=@($sourceFiles | Where-Object {($_.Attributes -band [IO.FileAttributes]::ReparsePoint) -ne 0})
                    if($linkedFiles.Count -gt 0){$verified=$false;Write-Log "Legacy archive $legacy contains linked files; keeping that source tree to avoid removing linked data." 'INFO'}
                    $nestedLinks=@(Get-ChildItem -LiteralPath $legacy -Recurse -Directory -Force -ErrorAction SilentlyContinue | Where-Object {($_.Attributes -band [IO.FileAttributes]::ReparsePoint) -ne 0})
                    if($nestedLinks.Count -gt 0){$verified=$false;Write-Log "Legacy archive $legacy contains nested junctions/symbolic links; keeping that source tree to avoid removing linked data." 'INFO'}
                }
                if($verified){
                    $legacyItem=Get-Item -LiteralPath $legacy -Force -ErrorAction Stop
                    if(($legacyItem.Attributes -band [IO.FileAttributes]::ReparsePoint) -ne 0){Remove-Item -LiteralPath $legacy -Force -ErrorAction Stop}
                    else{Remove-Item -LiteralPath $legacy -Recurse -Force -ErrorAction Stop}
                    Write-Log "Legacy archive $legacy was migrated and SHA-256 verified; the old path was removed after confirming all files in the portable Desktop folder." 'OK'
                }
            }
            if(Test-Path -LiteralPath $legacy){Write-Log "Legacy archive migration checked ${legacy}: copied=$copied identical=$identical conflicts=$conflicts partialFiles=$partialFiles. Any unresolved legacy files remain in place; the portable Desktop folder is the only active download root." 'INFO'}
        }catch{Write-Log "Could not fully migrate legacy archive $legacy; its files remain in place. Details: $($_.Exception.Message)" 'WARN'}
    }
    Write-Log "Persistent download/resume root: $script:DownloadRoot" 'OK'
    Write-Log "User-visible Desktop folder: $DesktopDownloadRoot" 'OK'
}

function Get-ArchiveVersionToken {
    param([string]$Text='')
    if([string]::IsNullOrWhiteSpace($Text)){return ''}
    $m=[regex]::Match($Text,'(?<![0-9])v?([0-9]{1,4}(?:\.[0-9]{1,4}){1,4})(?![0-9])')
    if($m.Success){return $m.Groups[1].Value}
    return ''
}

function Get-OfflineArchiveFileVersion {
    param([Parameter(Mandatory)][string]$Path)
    $pathVersion=Get-ArchiveVersionToken -Text $Path
    if([IO.Path]::GetExtension($Path) -in @('.exe','.dll')){
        try{
            $vi=[Diagnostics.FileVersionInfo]::GetVersionInfo($Path)
            foreach($candidate in @([string]$vi.ProductVersion,[string]$vi.FileVersion)){
                $v=Get-ArchiveVersionToken -Text $candidate
                if($v){return $v}
            }
        }catch{}
    }
    if([IO.Path]::GetExtension($Path) -ieq '.msi'){
        $installer=$null;$database=$null;$view=$null;$record=$null
        try{
            $installer=New-Object -ComObject WindowsInstaller.Installer
            $database=$installer.OpenDatabase($Path,0)
            $view=$database.OpenView("SELECT ``Value`` FROM ``Property`` WHERE ``Property``='ProductVersion'")
            $view.Execute();$record=$view.Fetch()
            if($record){$v=Get-ArchiveVersionToken -Text ([string]$record.StringData(1));if($v){return $v}}
        }catch{}finally{
            foreach($com in @($record,$view,$database,$installer)){if($null -ne $com -and [Runtime.InteropServices.Marshal]::IsComObject($com)){try{[void][Runtime.InteropServices.Marshal]::FinalReleaseComObject($com)}catch{}}}
        }
    }
    if([IO.Path]::GetExtension($Path) -in @('.msix','.msixbundle','.appx','.appxbundle')){
        $archive=$null
        try{
            [void](Add-Type -AssemblyName System.IO.Compression.FileSystem -ErrorAction SilentlyContinue)
            $archive=[IO.Compression.ZipFile]::OpenRead($Path)
            $entry=$archive.Entries | Where-Object {$_.FullName -match '(?i)(^|/)AppxManifest\.xml$|^AppxMetadata/AppxBundleManifest\.xml$'} | Select-Object -First 1
            if($entry){
                $reader=New-Object IO.StreamReader($entry.Open())
                try{$manifest=[xml]$reader.ReadToEnd()}finally{$reader.Dispose()}
                $identity=$manifest.SelectSingleNode('//*[local-name()="Identity"]')
                if($identity){$v=Get-ArchiveVersionToken -Text ([string]$identity.GetAttribute('Version'));if($v){return $v}}
            }
        }catch{}finally{if($archive){try{$archive.Dispose()}catch{}}}
    }
    return $pathVersion
}

function Get-OfflineStorePackageIdentityName {
    param([Parameter(Mandatory)][string]$Path)
    $archive=$null
    try{
        [void](Add-Type -AssemblyName System.IO.Compression.FileSystem -ErrorAction SilentlyContinue)
        $archive=[IO.Compression.ZipFile]::OpenRead($Path)
        $entry=$archive.Entries | Where-Object {$_.FullName -match '(?i)(^|/)AppxManifest\.xml$|^AppxMetadata/AppxBundleManifest\.xml$'} | Select-Object -First 1
        if(-not $entry){return ''}
        $reader=New-Object IO.StreamReader($entry.Open())
        try{$manifest=[xml]$reader.ReadToEnd()}finally{$reader.Dispose()}
        $identity=$manifest.SelectSingleNode('//*[local-name()="Identity"]')
        if($identity){return [string]$identity.GetAttribute('Name')}
    }catch{}finally{if($archive){try{$archive.Dispose()}catch{}}}
    return ''
}

function Initialize-OneTimeAppCache {
    $archiveRoot=[string]$script:DownloadRoot
    if([string]::IsNullOrWhiteSpace($archiveRoot)){$archiveRoot=[string]$DownloadRoot}
    if([string]::IsNullOrWhiteSpace($archiveRoot)){return $false}
    $script:AppCacheRoot=Join-Path $archiveRoot 'AppCache'
    $script:OneTimeAppCacheFile=Join-Path $script:AppCacheRoot 'ONE-TIME-PACKAGE-STATE.json'
    if($null -eq $script:OneTimeAppCacheReadError){$script:OneTimeAppCacheReadError=$false}
    if($null -eq $script:OneTimeAppCacheBlockingFailure){$script:OneTimeAppCacheBlockingFailure=$false}
    try{
        New-Item -ItemType Directory -Force -Path $script:AppCacheRoot -ErrorAction Stop|Out-Null
        if(-not (Test-Path -LiteralPath $script:OneTimeAppCacheFile -PathType Leaf)){
            $initial=[pscustomobject]@{Schema='one-time-components-v1';Updated=(Get-Date).ToString('o');Entries=@()}
            $initial|ConvertTo-Json -Depth 8|Set-Content -LiteralPath $script:OneTimeAppCacheFile -Encoding UTF8 -ErrorAction Stop
        }
        return $true
    }
    catch{Write-Log "Could not initialize the one-time AppCache folder: $($_.Exception.Message)" 'WARN';return $false}
}

function Get-OneTimeAppCacheContext {
    param([string]$Text='')
    if([string]::IsNullOrWhiteSpace($Text)){return $null}
    $blob=[string]$Text
    $stableName=''
    $category=''
    if($blob -match '(?i)LAV Filters.*(?:H\.264|MVC|libmfxsw).*\bx86\b|libmfxsw32'){
        $category='Media-Playback';$stableName='LAV-MVC-x86'
    }elseif($blob -match '(?i)LAV Filters.*(?:H\.264|MVC|libmfxsw).*\bx64\b|libmfxsw64'){
        $category='Media-Playback';$stableName='LAV-MVC-x64'
    }elseif($blob -match '(?i)LAV Filters'){
        $category='Media-Playback';$stableName='LAV-Core-Installer'
    }elseif($blob -match '(?i)madVR.*(?:Free-Codecs|installer|Setup)'){
        $category='Media-Playback';$stableName='madVR-Installer'
    }elseif($blob -match '(?i)MPC Video Renderer.*(?:Free-Codecs|archive|ZIP)'){
        $category='Media-Playback';$stableName='MPC-Video-Renderer-Archive'
    }elseif($blob -match '(?i)OpenCodec.*(?:Free-Codecs|x64|64-bit)'){
        $category='Media-Playback';$stableName='OpenCodec-x64-Installer'
    }elseif($blob -match '(?i)Innovation Platform Framework|\bIPF\b'){
        $category='Intel-XTU-Framework';$stableName='Intel-IPF'
    }elseif($blob -match '(?i)Intel.*(Dynamic Tuning|\bDTT\b|Processor Power Management|\bPPM\b|Platform Performance)'){
        $category='Intel-XTU-Framework'
        if($blob -match '(?i)Dynamic Tuning|\bDTT\b'){$stableName='Intel-Dynamic-Tuning'}
        elseif($blob -match '(?i)Processor Power Management|\bPPM\b'){$stableName='Intel-Processor-Power-Management'}
        else{$stableName='Intel-Platform-Performance'}
    }elseif($blob -match '(?i)Intel.*(Extreme Tuning Utility|\bXTU\b)'){
        $category='Intel-XTU-Utility';$stableName='Intel-XTU-Utility'
    }elseif($blob -match '(?i)NVIDIA|GeForce|VEN_10DE'){
        $category='NVIDIA'
        if($blob -match '(?i)(Audio Effects|\bAFX\b)'){$stableName='NVIDIA-Audio-Effects-SDK'}
        elseif($blob -match '(?i)(Video Effects|\bVFX\b)'){$stableName='NVIDIA-Video-Effects-SDK'}
        elseif($blob -match '(?i)(AR.?VR|\bAR\b|\bVR\b)'){$stableName='NVIDIA-AR-VR-Effects-SDK'}
        elseif($blob -match '(?i)NVIDIA\s*App|NVIDIAApp'){$stableName='NVIDIA-App'}
        elseif($blob -match '(?i)NVIDIA.*Broadcast.*SDK|Broadcast.*SDK'){$stableName='NVIDIA-Broadcast-SDK'}
        elseif($blob -match '(?i)NVIDIA.*Broadcast|Broadcast.*NVIDIA'){$stableName='NVIDIA-Broadcast-App'}
        elseif($blob -match '(?i)(Graphics|Display|GeForce|VGA).*(Driver|Package)?|NVIDIA.*Driver'){$stableName='NVIDIA-Graphics-Driver'}
        else{
            $clean=$blob -replace '(?i)https?://[^\s]+',' ' -replace '(?i)\b\d+(?:\.\d+){1,5}\b',' ' -replace '(?i)\b(ASUS|ROG|Driver|Drivers|Software|Package|Utility|Utilities|RTX|Series)\b',' '
            $tokens=@(($clean -replace '[^A-Za-z0-9]+',' ').Trim() -split '\s+' | Where-Object {$_} | Select-Object -First 5)
            $stableName='NVIDIA-'+($tokens -join '-')
        }
    }elseif($blob -match '(?i)(AMD.*(Radeon|Graphics|Display|VGA)|ATI.*(Radeon|Graphics|Display|VGA)|Radeon|VEN_1002)'){
        $category='AMD-Radeon-Driver';$stableName='AMD-Radeon-Driver'
    }else{return $null}

    $hardwareParts=if($category -eq 'Media-Playback'){@('SCOPE=Universal')}else{@("OEM=$($script:SystemManufacturer)|MODEL=$($script:SystemModel)")}
    foreach($device in @($script:CurrentLiveDevices)){
        if($null -eq $device){continue}
        $deviceText="$($device.Name) $($device.Manufacturer) $($device.PNPDeviceID) $($device.HardwareID) $($device.HardwareIds)"
        $match=$false
        if($category -eq 'Media-Playback'){$match=$false}
        elseif($category -eq 'NVIDIA'){$match=($deviceText -match '(?i)NVIDIA|GeForce|VEN_10DE')}
        elseif($category -eq 'AMD-Radeon-Driver'){$match=($deviceText -match '(?i)AMD.*(Radeon|Graphics|Display|VGA)|ATI.*(Radeon|Graphics|Display|VGA)|Radeon|VEN_1002')}
        elseif($stableName -eq 'Intel-IPF'){$match=($deviceText -match '(?i)Innovation Platform Framework|\bIPF\b|ACPI\\INTC')}
        else{$match=($deviceText -match '(?i)Intel|VEN_8086')}
        if($match){
            $deviceIds=@()
            if([string]$device.PNPDeviceID){$deviceIds+=,[string]$device.PNPDeviceID}
            foreach($id in @($device.HardwareID)+@($device.HardwareIds)){
                if([string]$id){$deviceIds+=,[string]$id}
            }
            if($deviceIds.Count -gt 0){$hardwareParts+=,(($deviceIds|Sort-Object -Unique) -join '&')}
        }
    }
    if($category -like 'Intel-*'){
        try{$cpu=Get-CimInstance Win32_Processor -ErrorAction Stop|Select-Object -First 1;if($cpu){$cpuIdentity=[string]$cpu.ProcessorId;if(-not $cpuIdentity){$cpuIdentity=[string]$cpu.Name};$hardwareParts+=,"CPU=$cpuIdentity"}}catch{}
    }
    $identityText=(@($hardwareParts|Sort-Object -Unique)-join '|')
    $sha=[Security.Cryptography.SHA256]::Create()
    try{$identityHash=([BitConverter]::ToString($sha.ComputeHash([Text.Encoding]::UTF8.GetBytes($identityText)))).Replace('-','').Substring(0,12)}finally{$sha.Dispose()}
    $key="$category-$stableName-$identityHash"
    $safeKey=($key -replace '[^A-Za-z0-9._-]','_')
    return [pscustomobject]@{Key=$safeKey;Category=$category;Name=$stableName;HardwareFingerprint=$identityHash}
}

function Get-OneTimeAppCacheEntries {
    if(-not $script:OneTimeAppCacheFile){[void](Initialize-OneTimeAppCache)}
    if(-not $script:OneTimeAppCacheFile -or -not(Test-Path -LiteralPath $script:OneTimeAppCacheFile -PathType Leaf)){return @()}
    try{
        $document=Get-Content -LiteralPath $script:OneTimeAppCacheFile -Raw -ErrorAction Stop|ConvertFrom-Json -ErrorAction Stop
        $script:OneTimeAppCacheReadError=$false
        return @($document.Entries)
    }catch{$script:OneTimeAppCacheReadError=$true;Write-Log "One-time AppCache flags could not be read; targeted downloads are blocked to prevent replacing a previously cached package. $($_.Exception.Message)" 'ERROR';return @()}
}

function Get-OneTimeAppCacheRecord {
    param([string]$Text='')
    $context=Get-OneTimeAppCacheContext -Text $Text
    if(-not $context){return $null}
    $matches=@(Get-OneTimeAppCacheEntries|Where-Object{[string]$_.Key -ieq [string]$context.Key}|Select-Object -Last 1)
    if($matches.Count -gt 0){return $matches[0]}
    return $null
}

function Test-OneTimeAppCacheArtifact {
    param([Parameter(Mandatory)]$Record)
    $path=[string]$Record.FilePath
    if(-not $path -or -not(Test-Path -LiteralPath $path -PathType Leaf)){return $false}
    try{
        $item=Get-Item -LiteralPath $path -ErrorAction Stop
        if($item.Length -le 0 -or [int64]$Record.FileLength -ne [int64]$item.Length){return $false}
        $actual=(Get-FileHash -LiteralPath $path -Algorithm SHA256 -ErrorAction Stop).Hash
        return ($actual -ieq [string]$Record.FileSHA256)
    }catch{return $false}
}

function Get-OneTimeAppCachePath {
    param([string]$Text='')
    $record=Get-OneTimeAppCacheRecord -Text $Text
    if($record -and [bool]$record.Downloaded -and (Test-OneTimeAppCacheArtifact -Record $record)){return [string]$record.FilePath}
    return ''
}

function Resolve-OneTimeAppCachePath {
    param([string]$Text='',[string]$FallbackPath='')
    $cached=Get-OneTimeAppCachePath -Text $Text
    if($cached){return $cached}
    return $FallbackPath
}

function Test-OneTimeAppCacheInstalled {
    param([string]$Text='')
    $record=Get-OneTimeAppCacheRecord -Text $Text
    return ($null -ne $record -and [bool]$record.Installed)
}

function Set-OneTimeAppCacheState {
    param(
        [Parameter(Mandatory)][string]$Text,
        [string]$Path='',
        [string]$Uri='',
        [string]$Version='',
        [string]$ExpectedSHA256='',
        [switch]$Downloaded,
        [switch]$Installed
    )
    $context=Get-OneTimeAppCacheContext -Text $Text
    if(-not $context){return $false}
    if(-not $script:OneTimeAppCacheFile -and -not(Initialize-OneTimeAppCache)){return $false}
    $entries=@(Get-OneTimeAppCacheEntries)
    if($Downloaded -and (-not $Path -or -not(Test-Path -LiteralPath $Path -PathType Leaf))){
        $script:OneTimeAppCacheBlockingFailure=$true
        Write-Log "[$($context.Name)] Refusing to record a downloaded flag because the selected file is missing. The related download phase will fail closed." 'ERROR'
        return $false
    }
    $existing=@($entries|Where-Object{[string]$_.Key -ieq [string]$context.Key}|Select-Object -Last 1)
    $prior=if($existing.Count -gt 0){$existing[0]}else{$null}
    $entry=[ordered]@{
        Key=$context.Key;Category=$context.Category;Name=$context.Name;HardwareFingerprint=$context.HardwareFingerprint
        Downloaded=([bool]($prior -and $prior.Downloaded));Installed=([bool]($prior -and $prior.Installed))
        FilePath=if($prior){[string]$prior.FilePath}else{''};FileSHA256=if($prior){[string]$prior.FileSHA256}else{''};FileLength=if($prior){[int64]$prior.FileLength}else{0}
        SourceUri=if($prior){[string]$prior.SourceUri}else{''};Version=if($prior){[string]$prior.Version}else{''};PublishedSHA256=if($prior){[string]$prior.PublishedSHA256}else{''}
        DownloadedAt=if($prior){[string]$prior.DownloadedAt}else{''};InstalledAt=if($prior){[string]$prior.InstalledAt}else{''};Updated=(Get-Date).ToString('o')
    }
    if($Downloaded -and $Path -and (Test-Path -LiteralPath $Path -PathType Leaf)){
        if($prior -and [bool]$prior.Downloaded -and (Test-OneTimeAppCacheArtifact -Record $prior)){
            Write-Log "[$($context.Name)] AppCache pins the first verified Desktop payload at $($prior.FilePath); the cached payload will not be replaced." 'INFO'
        }else{
            try{
                $item=Get-Item -LiteralPath $Path -ErrorAction Stop
                if($item.Length -le 0){throw 'Downloaded artifact is empty.'}
                $entry.FilePath=[IO.Path]::GetFullPath($Path)
                $entry.FileSHA256=(Get-FileHash -LiteralPath $Path -Algorithm SHA256 -ErrorAction Stop).Hash
                $entry.FileLength=[int64]$item.Length
                $entry.SourceUri=$Uri
                $entry.Version=$Version
                $entry.PublishedSHA256=$ExpectedSHA256
                $entry.Downloaded=$true
                $entry.DownloadedAt=(Get-Date).ToString('o')
            }catch{$script:OneTimeAppCacheBlockingFailure=$true;Write-Log "[$($context.Name)] Could not record the verified payload in AppCache: $($_.Exception.Message). The download phase will fail closed." 'ERROR';return $false}
        }
    }
    if($Installed){$entry.Installed=$true;$entry.InstalledAt=(Get-Date).ToString('o')}
    $next=@($entries|Where-Object{[string]$_.Key -ine [string]$context.Key})
    $next+=,[pscustomobject]$entry
    try{
        New-Item -ItemType Directory -Force -Path $script:AppCacheRoot -ErrorAction Stop|Out-Null
        $payload=[pscustomobject]@{Schema='one-time-components-v1';Updated=(Get-Date).ToString('o');Entries=@($next)}
        $temporary=$script:OneTimeAppCacheFile+'.tmp'
        $payload|ConvertTo-Json -Depth 8|Set-Content -LiteralPath $temporary -Encoding UTF8 -ErrorAction Stop
        Move-Item -LiteralPath $temporary -Destination $script:OneTimeAppCacheFile -Force -ErrorAction Stop
        return $true
    }catch{$script:OneTimeAppCacheBlockingFailure=$true;Write-Log "[$($context.Name)] Could not update one-time AppCache flags: $($_.Exception.Message). The related download phase will fail closed." 'ERROR';return $false}
}

function Get-OfflineCacheIndexRows {
    $indexPath=Join-Path ([string]$script:DownloadRoot) 'Download-Cache-Index.csv'
    if(Test-Path -LiteralPath $indexPath){
        try{return @(Import-Csv -LiteralPath $indexPath -ErrorAction Stop)}catch{Write-Log "Offline-cache index could not be read; file and version metadata will be checked directly: $($_.Exception.Message)" 'INFO'}
    }
    return @()
}

function Update-OfflineCacheIndex {
    param([Parameter(Mandatory)][string]$Uri,[Parameter(Mandatory)][string]$Destination,[string]$Label='File',[string]$ExpectedVersion='',[string]$PackageId='')
    try{
        $root=[string]$script:DownloadRoot
        if([string]::IsNullOrWhiteSpace($root) -or -not(Test-Path -LiteralPath $Destination -PathType Leaf)){return}
        $fullRoot=[IO.Path]::GetFullPath($root).TrimEnd('\')
        $fullPath=[IO.Path]::GetFullPath($Destination)
        if(-not $fullPath.StartsWith($fullRoot+'\',[StringComparison]::OrdinalIgnoreCase)){return}
        $relative=$fullPath.Substring($fullRoot.Length).TrimStart('\')
        $item=Get-Item -LiteralPath $fullPath -ErrorAction Stop
        $version=$ExpectedVersion
        if(-not $version){$version=Get-OfflineArchiveFileVersion -Path $fullPath}
        $hash=(Get-FileHash -LiteralPath $fullPath -Algorithm SHA256 -ErrorAction Stop).Hash
        $indexPath=Join-Path $root 'Download-Cache-Index.csv'
        $rows=@(Get-OfflineCacheIndexRows | Where-Object {[string]$_.RelativePath -ine $relative})
        $rows += [pscustomobject]@{RelativePath=$relative;FileName=$item.Name;Extension=$item.Extension;Version=$version;PackageId=$PackageId;Label=$Label;SourceUri=$Uri;SHA256=$hash;Length=[int64]$item.Length;Recorded=(Get-Date).ToString('o')}
        $rows | Export-Csv -LiteralPath $indexPath -NoTypeInformation -Encoding UTF8 -Force
    }catch{Write-Log "[$Label] Could not update the portable offline-cache index: $($_.Exception.Message)" 'INFO'}
}

function Test-OfflineArchiveCandidate {
    param([Parameter(Mandatory)][IO.FileInfo]$File,[Parameter(Mandatory)][string]$Uri,[Parameter(Mandatory)][string]$Destination,[string]$Label='File',[string]$ExpectedVersion='',[string]$ExpectedSHA256='')
    if($File.Length -le 0 -or $File.Name -match '(?i)\.partial$'){return $false}
    $expected=$ExpectedVersion
    if(-not $expected){$expected=Get-ArchiveVersionToken -Text "$Label $Destination $Uri"}
    $actual=Get-OfflineArchiveFileVersion -Path $File.FullName
    $record=$null
    try{
        $root=[IO.Path]::GetFullPath([string]$script:DownloadRoot).TrimEnd('\')
        $candidateFull=[IO.Path]::GetFullPath($File.FullName)
        if($candidateFull.StartsWith($root+'\',[StringComparison]::OrdinalIgnoreCase)){
            $relative=$candidateFull.Substring($root.Length).TrimStart('\')
            $record=@(Get-OfflineCacheIndexRows | Where-Object {[string]$_.RelativePath -ieq $relative} | Select-Object -Last 1)
            if($record.Count -gt 0){$record=$record[0]}else{$record=$null}
        }
    }catch{}
    if($ExpectedSHA256 -match '^[A-Fa-f0-9]{64}$'){
        try{$candidateHash=(Get-FileHash -LiteralPath $File.FullName -Algorithm SHA256 -ErrorAction Stop).Hash;if($candidateHash -ine $ExpectedSHA256){return $false}}catch{return $false}
    }
    if($expected){
        $recordVersion=if($record){[string]$record.Version}else{''}
        $compareVersion=if($actual){$actual}else{$recordVersion}
        if(-not $compareVersion){return $false}
        $expectedNorm=($expected -replace '[^0-9.]','').TrimEnd('.')
        $actualNorm=($compareVersion -replace '[^0-9.]','').TrimEnd('.')
        if($actualNorm -ne $expectedNorm -and -not $actualNorm.StartsWith($expectedNorm+'.',[StringComparison]::Ordinal)){return $false}
    }elseif(-not ($ExpectedSHA256 -match '^[A-Fa-f0-9]{64}$')){
        $sourceName='';try{$sourceName=[IO.Path]::GetFileName(([Uri]$Uri).AbsolutePath)}catch{}
        $recordedUri=if($record){[string]$record.SourceUri}else{''}
        $uriHasVersion=[bool](Get-ArchiveVersionToken -Text $sourceName)
        $sameVersionedFile=($uriHasVersion -and ($File.Name -ieq $sourceName -or $File.Name.EndsWith($sourceName,[StringComparison]::OrdinalIgnoreCase)))
        $sameLocalSource=$false
        if(($Uri -match '^[A-Za-z]:\\' -or $Uri -match '^\\\\') -and (Test-Path -LiteralPath $Uri -PathType Leaf)){
            try{$sameLocalSource=((Get-FileHash -LiteralPath $Uri -Algorithm SHA256 -ErrorAction Stop).Hash -ieq (Get-FileHash -LiteralPath $File.FullName -Algorithm SHA256 -ErrorAction Stop).Hash)}catch{}
        }
        if(-not $sameLocalSource -and -not $sameVersionedFile -and $recordedUri -ine $Uri){return $false}
    }
    return $true
}

function Find-ExistingArchiveFile {
    param([Parameter(Mandatory)][string]$Uri,[Parameter(Mandatory)][string]$Destination,[string]$Label='File',[string]$ExpectedVersion='',[string]$ExpectedSHA256='')
    # A portable cache hit must match the requested filename/source, the available
    # version metadata and any vendor SHA-256 before it can suppress a download.
    try{
        $archiveRoot=[string]$script:DownloadRoot
        if([string]::IsNullOrWhiteSpace($archiveRoot)){ $archiveRoot=[string]$DownloadRoot }
        if([string]::IsNullOrWhiteSpace($archiveRoot)){ $archiveRoot=[string](Split-Path $Destination -Parent) }
        if([string]::IsNullOrWhiteSpace($archiveRoot) -or -not(Test-Path -LiteralPath $archiveRoot)){return $null}
        $destinationName=[IO.Path]::GetFileName($Destination)
        $sourceName='';try{$sourceName=[IO.Path]::GetFileName(([Uri]$Uri).AbsolutePath)}catch{}
        $names=@()
        if($destinationName){$names+=,$destinationName}
        if($sourceName -and $sourceName -notin @('installer','download','package')){$names+=,$sourceName}
        $names=@($names | Select-Object -Unique)
        $candidates=@()
        if($destinationName -and (Test-Path -LiteralPath $Destination -PathType Leaf)){$candidates+=,(Get-Item -LiteralPath $Destination -Force -ErrorAction SilentlyContinue)}
        foreach($name in $names){
            if(-not $name){continue}
            $candidates+=@(Get-ChildItem -LiteralPath $archiveRoot -Recurse -File -Force -Filter $name -ErrorAction SilentlyContinue | Where-Object {$_.Name -ieq $name -or $_.Name.EndsWith($name,[StringComparison]::OrdinalIgnoreCase)})
        }
        $seen=@{}
        foreach($candidate in @($candidates | Where-Object {$_ -and $_.Length -gt 0} | Sort-Object -Property @{Expression={$_.FullName -ieq $Destination};Descending=$true},@{Expression='Length';Descending=$true},@{Expression='LastWriteTime';Descending=$true})){
            if($seen.ContainsKey($candidate.FullName)){continue};$seen[$candidate.FullName]=$true
            if(Test-OfflineArchiveCandidate -File $candidate -Uri $Uri -Destination $Destination -Label $Label -ExpectedVersion $ExpectedVersion -ExpectedSHA256 $ExpectedSHA256){return $candidate}
            Write-Log "[$Label] Cached candidate rejected because its version, source record or SHA-256 did not match: $($candidate.FullName)" 'INFO'
        }
    }catch{Write-Log "[$Label] Portable-cache search failed: $($_.Exception.Message)" 'WARN'}
    return $null
}

function Register-GlobalDownloadResult {
    param(
        [Parameter(Mandatory)][string]$Uri,
        [Parameter(Mandatory)][string]$Destination,
        [Parameter(Mandatory)][string]$Label,
        [Parameter(Mandatory)][bool]$Succeeded,
        [string]$ExpectedSHA256='',
        [string]$ErrorMessage=''
    )
    if(-not $script:DownloadAllContentMode){return}
    if($null -eq $script:GlobalDownloadLedger -or $script:GlobalDownloadLedger -isnot [hashtable]){$script:GlobalDownloadLedger=@{}}
    if($null -eq $script:GlobalDownloadHistory){$script:GlobalDownloadHistory=@()}
    if($null -eq $script:GlobalDownloadFailures){$script:GlobalDownloadFailures=@()}
    $full=$Destination
    try{$full=[IO.Path]::GetFullPath($Destination)}catch{}
    $entry=[pscustomobject]@{
        Label=$Label;Uri=$Uri;Destination=$full;Succeeded=$Succeeded
        ExpectedSHA256=$ExpectedSHA256;ErrorMessage=$ErrorMessage
        Recorded=(Get-Date).ToString('o')
    }
    $script:GlobalDownloadLedger[$full]=$entry
    # Use ordinary PowerShell arrays here. Windows PowerShell 5.1 can throw
    # "Argument types do not match" when generic List[T] instances are wrapped
    # or enumerated through array-subexpression/pipeline conversion.
    $script:GlobalDownloadHistory += ,$entry
    if(-not $Succeeded){$script:GlobalDownloadFailures += ,$entry}
}

function Invoke-GlobalDownloadReconciliation {
    param([string]$ReportPath,[string]$HardwareFingerprint='')
    $issues=@()
    $ledger=@{}
    if($null -ne $script:GlobalDownloadLedger -and $script:GlobalDownloadLedger -is [hashtable]){$ledger=$script:GlobalDownloadLedger}
    foreach($key in $ledger.Keys){
        $e=$ledger[$key]
        $reason=''
        if(-not $e.Succeeded){$reason=[string]$e.ErrorMessage;if([string]::IsNullOrWhiteSpace($reason)){$reason='Download operation reported failure.'}}
        elseif(-not (Test-Path -LiteralPath ([string]$e.Destination) -PathType Leaf)){$reason='Downloaded file is missing at reconciliation.'}
        else{
            try{
                $fi=Get-Item -LiteralPath ([string]$e.Destination) -ErrorAction Stop
                if($fi.Length -le 0){$reason='Downloaded file is empty.'}
                elseif([string]$e.ExpectedSHA256 -match '^[A-Fa-f0-9]{64}$'){
                    $actual=(Get-FileHash -LiteralPath ([string]$e.Destination) -Algorithm SHA256 -ErrorAction Stop).Hash
                    if($actual -ine [string]$e.ExpectedSHA256){$reason="SHA-256 mismatch at reconciliation. Expected $($e.ExpectedSHA256); actual $actual."}
                }
            }catch{$reason="Reconciliation inspection failed: $($_.Exception.Message)"}
        }
        if(-not [string]::IsNullOrWhiteSpace($reason)){$issues += ,[pscustomobject]@{Label=$e.Label;Uri=$e.Uri;Destination=$e.Destination;Reason=$reason}}
    }
    $historyCount=0
    if($null -ne $script:GlobalDownloadHistory){$historyCount=[int]$script:GlobalDownloadHistory.Count}
    $report=[pscustomobject]@{
        Version=$Version;Schema=$script:ContentCatalogSchema;HardwareFingerprint=$HardwareFingerprint;Checked=(Get-Date).ToString('o');TrackedDownloadCount=[int]$ledger.Count
        DownloadAttemptCount=$historyCount;Passed=($issues.Count -eq 0);Issues=$issues
    }
    try{$report | ConvertTo-Json -Depth 8 | Set-Content -LiteralPath $ReportPath -Encoding UTF8 -ErrorAction Stop}catch{Write-Log "Could not write global download reconciliation report: $($_.Exception.Message)" 'ERROR';return $false}
    if($issues.Count -gt 0){
        Write-Log "GLOBAL DOWNLOAD RECONCILIATION FAILED: $($issues.Count) tracked download(s) failed or did not pass final file/hash verification. Installation remains blocked." 'ERROR'
        foreach($i in $issues){Write-Log "DOWNLOAD FAILURE: $($i.Label) | URL=$($i.Uri) | DEST=$($i.Destination) | REASON=$($i.Reason)" 'ERROR'}
        return $false
    }
    Write-Log "GLOBAL DOWNLOAD RECONCILIATION PASSED: $($ledger.Count) tracked destination(s) exist and passed final size/hash checks." 'OK'
    return $true
}

function Invoke-FileDownloadWithProgressOnce {
    param([Parameter(Mandatory)][string]$Uri,[Parameter(Mandatory)][string]$Destination,[string]$Label='File',[string]$ExpectedSHA256='',[string]$ExpectedVersion='',[string]$Referer='')
    $tmp="$Destination.partial";$resp=$null;$stream=$null;$file=$null;$script:LastFileDownloadErrorMessage=[string]::Empty
    try{
        $oneTimeText="$Label $Uri $Destination"
        $oneTimeRecord=Get-OneTimeAppCacheRecord -Text $oneTimeText
        if($oneTimeRecord -and [bool]$oneTimeRecord.Downloaded){
            if(Test-OneTimeAppCacheArtifact -Record $oneTimeRecord){
                $pinnedPath=[string]$oneTimeRecord.FilePath
                Write-Log "[$Label] Reusing the first verified AppCache payload '$pinnedPath'; no second download or overwrite is permitted." 'OK'
                Update-OfflineCacheIndex -Uri ([string]$oneTimeRecord.SourceUri) -Destination $pinnedPath -Label $Label -ExpectedVersion ([string]$oneTimeRecord.Version)
                Register-GlobalDownloadResult -Uri ([string]$oneTimeRecord.SourceUri) -Destination $pinnedPath -Label $Label -Succeeded $true -ExpectedSHA256 ([string]$oneTimeRecord.FileSHA256)
                return $true
            }
            $script:OneTimeAppCacheBlockingFailure=$true
            $script:LastFileDownloadErrorMessage='AppCache contains a prior download flag but its pinned file is missing or failed SHA-256/size verification; automatic redownload is blocked.'
            Write-Log "[$Label] $($script:LastFileDownloadErrorMessage) The original Desktop package will not be overwritten." 'ERROR'
            Register-GlobalDownloadResult -Uri $Uri -Destination ([string]$oneTimeRecord.FilePath) -Label $Label -Succeeded $false -ExpectedSHA256 ([string]$oneTimeRecord.FileSHA256) -ErrorMessage $script:LastFileDownloadErrorMessage
            return $false
        }
        if($script:OneTimeAppCacheReadError){
            $script:OneTimeAppCacheBlockingFailure=$true
            $script:LastFileDownloadErrorMessage='AppCache state is unreadable; targeted package download is blocked to prevent an overwrite.'
            Write-Log "[$Label] $($script:LastFileDownloadErrorMessage)" 'ERROR'
            Register-GlobalDownloadResult -Uri $Uri -Destination $Destination -Label $Label -Succeeded $false -ExpectedSHA256 $ExpectedSHA256 -ErrorMessage $script:LastFileDownloadErrorMessage
            return $false
        }
        if((Get-OneTimeAppCacheContext -Text $oneTimeText) -and (Test-Path -LiteralPath $Destination -PathType Leaf)){
            try{
                $priorItem=Get-Item -LiteralPath $Destination -ErrorAction Stop
                if($priorItem.Length -le 0){throw 'The existing one-time package file is empty.'}
                if($ExpectedSHA256 -match '^[A-Fa-f0-9]{64}'){
                    $priorHash=(Get-FileHash -LiteralPath $Destination -Algorithm SHA256 -ErrorAction Stop).Hash
                    if($priorHash -ine $ExpectedSHA256){throw "The existing file hash ($priorHash) differs from the current published hash ($ExpectedSHA256)."}
                }
                $priorVersion=$ExpectedVersion
                if(-not $priorVersion){$priorVersion=Get-ArchiveVersionToken -Text "$Label $Destination $Uri"}
                [void](Set-OneTimeAppCacheState -Text $oneTimeText -Path $Destination -Uri $Uri -Version $priorVersion -ExpectedSHA256 $ExpectedSHA256 -Downloaded)
                $verifiedHash=(Get-FileHash -LiteralPath $Destination -Algorithm SHA256 -ErrorAction Stop).Hash
                Register-GlobalDownloadResult -Uri $Uri -Destination $Destination -Label $Label -Succeeded $true -ExpectedSHA256 $verifiedHash
                Write-Log "[$Label] Preserving the first existing Desktop file at $Destination; no second download or overwrite." 'OK'
                return $true
            }catch{
                $script:OneTimeAppCacheBlockingFailure=$true
                $script:LastFileDownloadErrorMessage="Existing one-time package is not safe to replace: $($_.Exception.Message)"
                Write-Log "[$Label] $($script:LastFileDownloadErrorMessage) The file is preserved and no replacement download will be attempted." 'ERROR'
                Register-GlobalDownloadResult -Uri $Uri -Destination $Destination -Label $Label -Succeeded $false -ExpectedSHA256 $ExpectedSHA256 -ErrorMessage $script:LastFileDownloadErrorMessage
                return $false
            }
        }
        $existingArchive=Find-ExistingArchiveFile -Uri $Uri -Destination $Destination -Label $Label -ExpectedVersion $ExpectedVersion -ExpectedSHA256 $ExpectedSHA256
        if($existingArchive){
            $existingPath=[string]$existingArchive.FullName
            if($existingPath -ine [IO.Path]::GetFullPath($Destination)){
                if(Get-OneTimeAppCacheContext -Text $oneTimeText){
                    $Destination=$existingPath
                    $tmp="$Destination.partial"
                    Write-Log "[$Label] Keeping the first archived AppCache candidate in place at $Destination; no duplicate copy or overwrite." 'INFO'
                }else{
                    New-Item -ItemType Directory -Force -Path (Split-Path $Destination -Parent)|Out-Null
                    Copy-Item -LiteralPath $existingPath -Destination $Destination -Force -ErrorAction Stop
                }
            }
            $expectedVersion=$ExpectedVersion
            if(-not $expectedVersion){$expectedVersion=Get-ArchiveVersionToken -Text "$Label $Destination $Uri"}
            Write-Log "[$Label] Reused verified offline-cache file '$existingPath' (version=$expectedVersion, type=$($existingArchive.Extension)); network download skipped." 'OK'
            Update-OfflineCacheIndex -Uri $Uri -Destination $Destination -Label $Label -ExpectedVersion $expectedVersion
            [void](Set-OneTimeAppCacheState -Text $oneTimeText -Path $Destination -Uri $Uri -Version $expectedVersion -ExpectedSHA256 $ExpectedSHA256 -Downloaded)
            Register-GlobalDownloadResult -Uri $Uri -Destination $Destination -Label $Label -Succeeded $true -ExpectedSHA256 $ExpectedSHA256
            return $true
        }
        if(Test-Path $tmp){Remove-Item $tmp -Force -ErrorAction SilentlyContinue};New-Item -ItemType Directory -Force -Path (Split-Path $Destination -Parent)|Out-Null
        [Net.ServicePointManager]::SecurityProtocol=[Net.SecurityProtocolType]::Tls12
        $req=[Net.HttpWebRequest]::Create($Uri);$req.Method='GET';$req.AllowAutoRedirect=$true;$req.Timeout=60000;$req.ReadWriteTimeout=60000;$req.UserAgent='Mozilla/5.0 (Windows NT 10.0; Win64; x64) ROG-G635LW-Installer-v64';$req.Accept='*/*';if($Referer){$req.Referer=$Referer}
        Write-Log "[$Label] DOWNLOAD START: $Uri" 'STEP'
        $resp=$req.GetResponse();$total=$resp.ContentLength;$stream=$resp.GetResponseStream();$file=[IO.File]::Open($tmp,[IO.FileMode]::Create,[IO.FileAccess]::Write,[IO.FileShare]::None);$buffer=New-Object byte[] (1024*1024);$received=[int64]0;$sw=[Diagnostics.Stopwatch]::StartNew();$lastLog=$sw.Elapsed.TotalSeconds;$lastReceived=[int64]0
        if($total -gt 0){Write-Log "[$Label] 0.0% | 0.0 / $([math]::Round($total/1MB,1)) MB | 0.0 MB/s" 'INFO'}else{Write-Log "[$Label] 0.0% | content length unknown | starting transfer..." 'INFO'}
        while(($read=$stream.Read($buffer,0,$buffer.Length))-gt 0){
            $file.Write($buffer,0,$read);$received+=$read
            $elapsed=[math]::Max($sw.Elapsed.TotalSeconds,0.001);$rate=($received/1MB)/$elapsed
            if($total -gt 0){$pct=[math]::Min(100,[math]::Round(($received/$total)*100,1));$mb=[math]::Round($received/1MB,1);$tm=[math]::Round($total/1MB,1);Write-Progress -Id 17 -Activity "Downloading $Label" -Status "$pct% | $mb / $tm MB | $([math]::Round($rate,1)) MB/s" -PercentComplete ([int]$pct)}else{$pct=0;$mb=[math]::Round($received/1MB,1);Write-Progress -Id 17 -Activity "Downloading $Label" -Status "$mb MB | $([math]::Round($rate,1)) MB/s" -PercentComplete 0}
            # Write a real terminal log line at least once per second, so progress is visible even when the host hides Write-Progress.
            if(($sw.Elapsed.TotalSeconds-$lastLog) -ge 1.0){
                if($total -gt 0){Write-Log "[$Label] $pct% | $mb / $tm MB | $([math]::Round($rate,1)) MB/s" 'INFO'}else{Write-Log "[$Label] $mb MB transferred | $([math]::Round($rate,1)) MB/s | total size unknown" 'INFO'}
                $lastLog=$sw.Elapsed.TotalSeconds;$lastReceived=$received
            }
        }
        $file.Close();$file=$null;$stream.Close();$stream=$null;$resp.Close();$resp=$null;$sw.Stop();Write-Progress -Id 17 -Activity "Downloading $Label" -Completed;Move-Item $tmp $Destination -Force
        $size=(Get-Item $Destination).Length;if($size -le 0){throw 'Downloaded file is empty.'}
        $finalRate=if($sw.Elapsed.TotalSeconds -gt 0){[math]::Round(($size/1MB)/$sw.Elapsed.TotalSeconds,1)}else{0}
        if($ExpectedSHA256 -match '^[A-Fa-f0-9]{64}$'){$actual=(Get-FileHash -LiteralPath $Destination -Algorithm SHA256).Hash;if($actual -ne $ExpectedSHA256.ToUpperInvariant()){Remove-Item $Destination -Force -ErrorAction SilentlyContinue;throw "SHA-256 mismatch. Expected $ExpectedSHA256 but received $actual."};Write-Log "[$Label] DOWNLOAD COMPLETE: 100.0% | $([math]::Round($size/1MB,1)) MB | average $finalRate MB/s | SHA-256 verified." 'OK'}else{Write-Log "[$Label] DOWNLOAD COMPLETE: 100.0% | $([math]::Round($size/1MB,1)) MB | average $finalRate MB/s | no vendor SHA-256 was exposed." 'OK'}
        $expectedVersion=$ExpectedVersion
        if(-not $expectedVersion){$expectedVersion=Get-ArchiveVersionToken -Text "$Label $Destination $Uri"}
        Update-OfflineCacheIndex -Uri $Uri -Destination $Destination -Label $Label -ExpectedVersion $expectedVersion
        [void](Set-OneTimeAppCacheState -Text $oneTimeText -Path $Destination -Uri $Uri -Version $expectedVersion -ExpectedSHA256 $ExpectedSHA256 -Downloaded)
        Register-GlobalDownloadResult -Uri $Uri -Destination $Destination -Label $Label -Succeeded $true -ExpectedSHA256 $ExpectedSHA256
        return $true
    }catch{$script:LastFileDownloadErrorMessage=$_.Exception.Message;Write-Progress -Id 17 -Activity "Downloading $Label" -Completed;try{$file.Close()}catch{};try{$stream.Close()}catch{};try{$resp.Close()}catch{};if(Test-Path $tmp){Remove-Item $tmp -Force -ErrorAction SilentlyContinue};Write-Log "[$Label] Download attempt failed: $($_.Exception.Message)" 'INFO';Register-GlobalDownloadResult -Uri $Uri -Destination $Destination -Label $Label -Succeeded $false -ExpectedSHA256 $ExpectedSHA256 -ErrorMessage $_.Exception.Message;return $false}
}

function Invoke-FileDownloadWithProgress {
    param([Parameter(Mandatory)][string]$Uri,[Parameter(Mandatory)][string]$Destination,[string]$Label='File',[string]$ExpectedSHA256='',[string]$ExpectedVersion='',[string]$Referer='')
    $maxAttempts=3
    for($attempt=1;$attempt -le $maxAttempts;$attempt++){
        $script:LastFileDownloadErrorMessage=[string]::Empty
        $ok=Invoke-FileDownloadWithProgressOnce -Uri $Uri -Destination $Destination -Label $Label -ExpectedSHA256 $ExpectedSHA256 -ExpectedVersion $ExpectedVersion -Referer $Referer
        if($ok){
            if($attempt -gt 1){Write-Log "[$Label] Download recovered on attempt $attempt of $maxAttempts after a transient network interruption." 'OK'}
            if($script:UPnPDevicesInstall){Set-PnPInstallCheckpointCurrent -Status 'Downloaded' -Label $Label -Path $Destination -SourceArchivePath $Destination -Version $ExpectedVersion}
            return $true
        }
        $lastMessage=[string]$script:LastFileDownloadErrorMessage
        $transient=($lastMessage -match '(?i)(forcibly closed|connection[^.]*reset|transport connection[^.]*closed|timed out|timeout|temporarily unavailable|server returned an error: \((408|429|500|502|503|504)\))')
        if(-not $transient -or $attempt -ge $maxAttempts){
            if([string]::IsNullOrWhiteSpace($lastMessage)){$lastMessage='The package failed an existing archive or integrity check.'}
            Write-Log "[$Label] Download did not succeed after $attempt attempt(s): $lastMessage" 'WARN'
            return $false
        }
        Write-Log "[$Label] Transient network interruption on attempt $attempt of ${maxAttempts}: $lastMessage Retrying in 5 seconds." 'INFO'
        Start-Sleep -Seconds 5
    }
    return $false
}

function Export-DownloadManifest {
    param([Parameter(Mandatory)]$Packages)
    try{$manifest=Join-Path $DownloadRoot 'Download-Manifest.csv';@($Packages|Select-Object Category,Title,Version,TargetArchitecture,ArchitectureRank,IsDriverPackage,ReleaseDate,DownloadUrl,SHA256,LocalPath,DownloadStatus,InstallStatus|Export-Csv -NoTypeInformation -Encoding UTF8 -LiteralPath $manifest);Write-Log "Download manifest: $manifest" 'OK'}catch{Write-Log "Could not write download manifest: $($_.Exception.Message)" 'WARN'}
}

function Find-ExistingContentFile {
    param([Parameter(Mandatory)][string]$FileName,[string]$PreferredPath='',[string]$Uri='',[string]$Label='File',[string]$ExpectedVersion='',[string]$ExpectedSHA256='')
    try {
        if(-not (Test-Path -LiteralPath $DownloadRoot)) { return $null }
        $leaf=[IO.Path]::GetFileName($FileName)
        if(-not $leaf){ return $null }
        if($Uri -and $PreferredPath){return Find-ExistingArchiveFile -Uri $Uri -Destination $PreferredPath -Label $Label -ExpectedVersion $ExpectedVersion -ExpectedSHA256 $ExpectedSHA256}
        $hits=@(Get-ChildItem -LiteralPath $DownloadRoot -Recurse -File -Filter $leaf -ErrorAction SilentlyContinue |
            Where-Object { $_.Length -gt 0 -and $_.Name -notmatch '(?i)\.partial$' } | Sort-Object FullName)
        foreach($hit in $hits){
            $version=$ExpectedVersion
            if(-not $version){$version=Get-ArchiveVersionToken -Text "$Label $PreferredPath $FileName"}
            $actual=Get-OfflineArchiveFileVersion -Path $hit.FullName
            if($version -and $actual -and $actual -ine $version -and -not $actual.StartsWith($version+'.',[StringComparison]::Ordinal)){continue}
            if($ExpectedSHA256 -match '^[A-Fa-f0-9]{64}'){
                $actualHash=(Get-FileHash -LiteralPath $hit.FullName -Algorithm SHA256 -ErrorAction Stop).Hash
                if($actualHash -ine $ExpectedSHA256){continue}
            }elseif($version -and -not $actual){continue}
            return $hit
        }
    } catch {}
    return $null
}

function Invoke-OfficialDownloadAndInstall {
    param([Parameter(Mandatory)][string]$Label,[Parameter(Mandatory)][string]$Uri,[Parameter(Mandatory)][string]$Destination,[string]$SHA256='',[string]$Arguments='',[string]$Mode='Auto',[switch]$Install)
    $expectedVersion=Get-ArchiveVersionToken -Text "$Label $Destination $Uri"
    if($script:UPnPDevicesInstall){
        $versionTag=if($expectedVersion){($expectedVersion -replace '[^A-Za-z0-9._-]','_')}else{'unversioned'}
        $destinationDirectory=Split-Path -Parent $Destination
        $destinationLeaf=Split-Path -Leaf $Destination
        $destinationExtension=[IO.Path]::GetExtension($destinationLeaf)
        $destinationBase=[IO.Path]::GetFileNameWithoutExtension($destinationLeaf)
        if($destinationBase -notmatch ('(?i)-v'+[regex]::Escape($versionTag)+'$')){$Destination=Join-Path $destinationDirectory ("{0}-v{1}{2}" -f $destinationBase,$versionTag,$destinationExtension)}
    }
    $oneTimeText="$Label $Uri $Destination"
    $oneTimeRecord=Get-OneTimeAppCacheRecord -Text $oneTimeText
    $pinnedAppCache=$false
    if($oneTimeRecord -and [bool]$oneTimeRecord.Installed -and -not $script:OverwriteExisting -and -not $script:ForceOfflineInstall){
        Write-Log "[$Label] AppCache confirms successful installation for this hardware; no download, overwrite or installer replay." 'OK'
        return [pscustomobject]@{Downloaded=$true;Installed=$true;ExitCode=0;Path=[string]$oneTimeRecord.FilePath;AppCacheHit=$true}
    }
    if($oneTimeRecord -and [bool]$oneTimeRecord.Downloaded){
        if(Test-OneTimeAppCacheArtifact -Record $oneTimeRecord){
            $Destination=[string]$oneTimeRecord.FilePath
            $Uri=[string]$oneTimeRecord.SourceUri
            $SHA256=[string]$oneTimeRecord.PublishedSHA256
            $expectedVersion=[string]$oneTimeRecord.Version
            $pinnedAppCache=$true
            Write-Log "[$Label] AppCache pins the original verified payload '$Destination' (version=$expectedVersion)." 'INFO'
        }else{
            $script:OneTimeAppCacheBlockingFailure=$true
            Write-Log "[$Label] AppCache's first-download file is missing or changed. No replacement download or overwrite will be attempted." 'ERROR'
            return [pscustomobject]@{Downloaded=$false;Installed=$false;ExitCode=$null;Path=[string]$oneTimeRecord.FilePath;AppCacheBlocked=$true}
        }
    }elseif($script:OneTimeAppCacheReadError -and (Get-OneTimeAppCacheContext -Text $oneTimeText)){
        $script:OneTimeAppCacheBlockingFailure=$true
        Write-Log "[$Label] AppCache state is unreadable; targeted download is blocked." 'ERROR'
        return [pscustomobject]@{Downloaded=$false;Installed=$false;ExitCode=$null;Path=$Destination;AppCacheBlocked=$true}
    }
    $existing=if($pinnedAppCache){Get-Item -LiteralPath $Destination -ErrorAction Stop}else{Find-ExistingContentFile -FileName ([IO.Path]::GetFileName($Destination)) -PreferredPath $Destination -Uri $Uri -Label $Label -ExpectedVersion $expectedVersion -ExpectedSHA256 $SHA256}
    if($existing){
        if(([IO.Path]::GetFullPath($existing.FullName)) -ine ([IO.Path]::GetFullPath($Destination))){
            if(Get-OneTimeAppCacheContext -Text $oneTimeText){
                $Destination=[string]$existing.FullName
                Write-Log "[$Label] Keeping the first portable AppCache payload in place at $Destination; no duplicate copy or overwrite." 'OK'
            }else{
                New-Item -ItemType Directory -Force -Path (Split-Path $Destination -Parent)|Out-Null
                Copy-Item -LiteralPath $existing.FullName -Destination $Destination -Force
                Write-Log "[$Label] Reusing existing installer from the portable Desktop cache: $($existing.FullName) (no re-download)." 'OK'
            }
        } else {
            Write-Log "[$Label] Installer already exists locally: $Destination (no re-download)." 'OK'
        }
        if($SHA256 -match '^[A-Fa-f0-9]{64}$'){
            try{
                $actual=(Get-FileHash -LiteralPath $Destination -Algorithm SHA256 -ErrorAction Stop).Hash
                if($actual -ieq $SHA256){Write-Log "[$Label] Existing local installer SHA-256 verified." 'OK'}
                else{Write-Log "[$Label] Existing local installer SHA-256 differs from the current vendor value; rejecting it. Expected $SHA256; found $actual." 'ERROR';Register-GlobalDownloadResult -Uri $Uri -Destination $Destination -Label $Label -Succeeded $false -ExpectedSHA256 $SHA256 -ErrorMessage 'Existing local installer SHA-256 differs from current vendor value.';return [pscustomobject]@{Downloaded=$false;Installed=$false;ExitCode=$null;Path=$Destination;IntegrityFailed=$true}}
            }catch{Register-GlobalDownloadResult -Uri $Uri -Destination $Destination -Label $Label -Succeeded $false -ExpectedSHA256 $SHA256 -ErrorMessage $_.Exception.Message;return [pscustomobject]@{Downloaded=$false;Installed=$false;ExitCode=$null;Path=$Destination;IntegrityFailed=$true}}
        }
        if((Get-Item -LiteralPath $Destination -ErrorAction Stop).Length -le 0){Register-GlobalDownloadResult -Uri $Uri -Destination $Destination -Label $Label -Succeeded $false -ExpectedSHA256 $SHA256 -ErrorMessage 'Existing installer file is empty.';return [pscustomobject]@{Downloaded=$false;Installed=$false;ExitCode=$null;Path=$Destination}}
        Update-OfflineCacheIndex -Uri $Uri -Destination $Destination -Label $Label -ExpectedVersion $expectedVersion
        [void](Set-OneTimeAppCacheState -Text $oneTimeText -Path $Destination -Uri $Uri -Version $expectedVersion -ExpectedSHA256 $SHA256 -Downloaded)
        Register-GlobalDownloadResult -Uri $Uri -Destination $Destination -Label $Label -Succeeded $true -ExpectedSHA256 $SHA256
    } else {
        if(Test-Path -LiteralPath (Join-Path $DownloadRoot 'ALL-CONTENT-DOWNLOAD-COMPLETE.json')){
            Write-Log "[$Label] INSTALLATION BLOCKED: the global content-download phase is complete but the required local installer is missing. No network download is permitted now." 'ERROR'
            return [pscustomobject]@{Downloaded=$false;Installed=$false;ExitCode=$null;Path=$Destination;DownloadBlocked=$true}
        }
        $ok=Invoke-FileDownloadWithProgress -Uri $Uri -Destination $Destination -Label $Label -ExpectedSHA256 $SHA256 -ExpectedVersion $expectedVersion
        if(-not$ok){return [pscustomobject]@{Downloaded=$false;Installed=$false;ExitCode=$null;Path=$Destination}}
        [void](Set-OneTimeAppCacheState -Text $oneTimeText -Path $Destination -Uri $Uri -Version $expectedVersion -ExpectedSHA256 $SHA256 -Downloaded)
    }
    if(-not$Install){return [pscustomobject]@{Downloaded=$true;Installed=$false;ExitCode=$null;Path=$Destination}}
    if($script:DownloadAllContentMode){Write-Log "[$Label] DOWNLOAD-ONLY PREPARATION: installer execution is blocked until the complete content-download phase has finished. File retained at $Destination" 'OK';return [pscustomobject]@{Downloaded=$true;Installed=$false;ExitCode=$null;Path=$Destination;DownloadOnly=$true}}
    $installerResult=Invoke-UnattendedInstaller -Label $Label -Path $Destination -Arguments $Arguments -Mode $Mode -WorkingDirectory (Split-Path $Destination -Parent) -SourceArchivePath $Destination -Version $expectedVersion
    if($installerResult.Installed){[void](Set-OneTimeAppCacheState -Text $oneTimeText -Path $Destination -Uri $Uri -Version $expectedVersion -ExpectedSHA256 $SHA256 -Downloaded -Installed)}
    return [pscustomobject]@{Downloaded=$true;Installed=[bool]$installerResult.Installed;ExitCode=$installerResult.ExitCode;Path=$Destination;Skipped=[bool]$installerResult.Skipped;RestartViolation=[bool]$installerResult.RestartViolation}
}


function Get-OSArchitecturePreference {
    try {
        if ([Environment]::Is64BitOperatingSystem) { return 'x64' }
    } catch {}
    return 'x86'
}

function Test-PackageLooksLikeDriver {
    param([Parameter(Mandatory)]$Package)
    $t = "$($Package.Category) $($Package.Title) $($Package.DownloadUrl)"
    # Intel graphics Store companions are applications, not driver packages.
    # Explicitly exclude both the legacy Command Center app and newer Intel Graphics Software app.
    if($t -match '(?i)Intel.*Graphic.*(Command\s*Center|Software\s*(Application|Installer)?)|Graphic\s*Command\s*Center|Command\s*Center\s*Application' -or
       $t -match '(?i)apps\.microsoft\.com/(?:store/)?(?:detail|apps)/9P8K5G2MWW6Z|apps\.microsoft\.com/store/apps/9PLFNLNT3G5G') { return $false }
    return ($t -match '(?i)driver|chipset|graphics|display|audio|sound|bluetooth|wireless|wlan|lan|ethernet|serial.?io|dynamic.?tuning|management.?engine|csme|vpu|gna|neural|smart.?sound|sst|touchpad|camera|card.?reader|storage|rst|rapid.?storage|thunderbolt|usb|firmware.?driver')
}

function Get-StoreAppDefinitionForAsusPackage {
    param([Parameter(Mandatory)]$Package)
    $t = "$($Package.Category) $($Package.Title) $($Package.DownloadUrl)"
    $defs=@(
        [pscustomobject]@{Name='Intel Graphics Software';Id='9P8K5G2MWW6Z';Pattern='IntelGraphicsSoftware|Intel.*Graphics.*Software|9P8K5G2MWW6Z';Titles='Intel.*Graphics.*Software(?:\s*(?:Application|Installer))?|Graphics.*Software.*Application';RequiredDriverPattern='Intel.*(Graphics|Display|Arc)|VEN_8086'},
        [pscustomobject]@{Name='Intel Graphics Command Center';Id='9PLFNLNT3G5G';Pattern='IntelGraphicsExperience|AppUp\.IntelGraphicsExperience|IGCC|Intel.*Graphic.*Command\s*Center|9PLFNLNT3G5G';Titles='Intel.*Graphic.*Command\s*Center|Graphic.*Command\s*Center|Command\s*Center\s*Application';RequiredDriverPattern='Intel.*(Graphics|Display|Arc)|VEN_8086&DEV_7D67'},
        [pscustomobject]@{Name='NVIDIA Control Panel';Id='9NF8H0H7WMLT';Pattern='NVIDIA.*Control.*Panel|NVIDIACorp\.NVIDIAControlPanel|9NF8H0H7WMLT';Titles='NVIDIA Control Panel|NVIDIA.*Control Panel Application';RequiredDriverPattern='NVIDIA.*(Graphics|Display)|VEN_10DE'},
        [pscustomobject]@{Name='MyASUS';Id='9N7R5S6B0ZZH';Pattern='MyASUS|9N7R5S6B0ZZH';Titles='^MyASUS$|MyASUS';RequiredDriverPattern='ASUS'},
        [pscustomobject]@{Name='Realtek Audio Control';Id='9P2B8MCSVPLN';Pattern='Realtek.*Audio.*Control|RealtekAudioControl|9P2B8MCSVPLN';Titles='Realtek.*Audio Control';RequiredDriverPattern='Realtek.*Audio|HDAUDIO'},
        [pscustomobject]@{Name='Dolby Access';Id='9N0866FS04W8';Pattern='Dolby.*Access|9N0866FS04W8';Titles='Dolby Access';RequiredDriverPattern='Dolby'},
        [pscustomobject]@{Name='Armoury Crate';Id='9PM9DFQRDH3F';Pattern='Armoury.*Crate|ArmouryCrate|9PM9DFQRDH3F';Titles='Armoury Crate';RequiredDriverPattern='ASUS'},
        [pscustomobject]@{Name='Aura Creator';Id='9MWZ3VLW5HBW';Pattern='Aura.*Creator|9MWZ3VLW5HBW';Titles='Aura Creator';RequiredDriverPattern='ASUS'}
    )
    foreach($d in $defs){
        if($t -match $d.Titles -or $t -match [regex]::Escape($d.Id)){ return $d }
    }
    # ASUS can expose Microsoft Store URLs without putting the Store product name in the title.
    # Accept only a URL that contains a plausible 12-character Microsoft Store product ID.
    if($t -match '(?i)(?:apps\.microsoft\.com|microsoft\.com/store|microsoft\.com/p/)'){
        $m=[regex]::Match($t,'(?i)(?<![A-Z0-9])[A-Z0-9]{12}(?![A-Z0-9])')
        if($m.Success){
            return [pscustomobject]@{Name=[string]$Package.Title;Id=$m.Value.ToUpperInvariant();Pattern=[regex]::Escape([string]$Package.Title);Titles=[regex]::Escape([string]$Package.Title);RequiredDriverPattern=''}
        }
    }
    return $null
}

function Test-PackageIsMicrosoftStoreApp {
    param([Parameter(Mandatory)]$Package)
    return ($null -ne (Get-StoreAppDefinitionForAsusPackage -Package $Package))
}

function Test-StoreAppInstalled {
    param([Parameter(Mandatory)]$Package)
    $def=Get-StoreAppDefinitionForAsusPackage -Package $Package
    if(-not $def){ return $false }
    $pattern=[string]$def.Pattern
    # NVIDIA Control Panel is registered under the package identity
    # NVIDIACorp.NVIDIAControlPanel (not necessarily a display/graphics title).
    if([string]$def.Id -eq '9NF8H0H7WMLT'){
        $pattern='(?i)NVIDIACorp\.NVIDIAControlPanel|NVIDIAControlPanel|NVIDIA.*Control.*Panel|9NF8H0H7WMLT'
    }
    $apps=@()
    try {
        $apps=@(Get-AppxPackage -ErrorAction SilentlyContinue | Where-Object {
            "$($_.Name) $($_.PackageFamilyName) $($_.PackageFullName)" -match $pattern
        })
    } catch {}
    if($apps.Count -gt 0){ return $true }
    try {
        $apps=@(Get-AppxPackage -AllUsers -ErrorAction SilentlyContinue | Where-Object {
            "$($_.Name) $($_.PackageFamilyName) $($_.PackageFullName)" -match $pattern
        })
    } catch {}
    return ($apps.Count -gt 0)
}

function Test-CompanionPrerequisitesSatisfied {
    param([Parameter(Mandatory)]$Package,[Parameter(Mandatory)]$InstalledDrivers)
    $t="$($Package.Title) $($Package.Category) $($Package.DownloadUrl)"
    if($t -match '(?i)Intel.*Graphic.*(Command\s*Center|Software)|9PLFNLNT3G5G|9P8K5G2MWW6Z') {
        $gfx=@($InstalledDrivers | Where-Object {
            $id=[string]$_.DeviceID
            $name=[string]$_.DeviceName
            $ver=[string]$_.DriverVersion
            $status=[string]$_.Status
            (($id -match '(?i)VEN_8086&DEV_7D67') -or ($name -match '(?i)Intel.*(Graphics|Display|Arc)')) -and
            ($ver -match '\d') -and ($status -notmatch '(?i)error|unknown')
        })
        if($gfx.Count -gt 0) {
            Write-Log "COMPANION GATE: Intel graphics Store companion '$($Package.Title)' is allowed because the Intel graphics driver/device is present in the live installed-driver inventory." 'OK'
            return $true
        }
        Write-Log "COMPANION GATE: Intel graphics Store companion '$($Package.Title)' is deferred because the Intel graphics driver/device is not yet present. No Store application will be installed before its driver prerequisite." 'WARN'
        return $false
    }
    return $true
}

function Sort-PackagesForDependencyOrder {
    # v66: deliberately avoid a parameter named $Packages. PowerShell variable names
    # are case-insensitive, so a caller/local variable named $packages can otherwise
    # collide with the parameter and produce a misleading null-binding failure.
    param([AllowNull()][object[]]$InputPackages)
    $dependencyInput=@($InputPackages)
    $driver=@($dependencyInput | Where-Object { Test-PackageLooksLikeDriver -Package $_ })
    $software=@($dependencyInput | Where-Object { -not (Test-PackageLooksLikeDriver -Package $_) })
    # Within the driver phase, keep the required Intel graphics/platform ordering first.
    $ig=@($driver | Where-Object {
        $t="$($_.Category) $($_.Title)"; $raw=''; try{$raw=$_.Raw|ConvertTo-Json -Depth 20 -Compress}catch{}
        (($t -match '(?i)Intel.*(Graphic|Graphics|Display)') -or ($raw -match '(?i)ArrowLake.?HX|7D67|Intel.*Graphics.*Driver|Intel Graphic driver')) -and $t -notmatch '(?i)Command\s*Center|Application'
    })
    $ipf=@($driver | Where-Object {
        $t="$($_.Category) $($_.Title)"; $t -match '(?i)Innovation Platform Framework|\bIPF\b'
    }) | Where-Object { $ig -notcontains $_ }
    $ip=@($driver | Where-Object {
        $t="$($_.Category) $($_.Title)"; $t -match '(?i)Intel.*(Chipset|Platform Power Management|Serial IO|Dynamic Tuning|Converged Security|Management Engine|VPU|Platform Monitoring|Gaussian|Neural|SST|Smart Sound)|\b(Chipset|Platform Power Management|Intel\(R\) Serial IO|Intel Dynamic Tuning|Intel Converged Security|Intel VPU|Intel Platform Monitoring|Intel Gaussian|Intel\(R\) SST)\b'
    }) | Where-Object { $ig -notcontains $_ -and $ipf -notcontains $_ }
    # v45: storage and wired LAN are explicit high-priority driver groups. They are
    # removed from the generic bucket and processed immediately after Intel platform
    # prerequisites, so IRST/VMD and Realtek LAN cannot be buried behind later software.
    $irst=@($driver | Where-Object { "$($_.Category) $($_.Title)" -match '(?i)Intel.*Rapid Storage|\bIRST\b|Rapid Storage|\bRST\b|VMD|Volume Management' })
    $lan=@($driver | Where-Object { "$($_.Category) $($_.Title)" -match '(?i)Realtek.*LAN|LAN Driver|RTL8111H|RTL8125D' }) | Where-Object { $irst -notcontains $_ }
    $other=@($driver | Where-Object { $ig -notcontains $_ -and $ipf -notcontains $_ -and $ip -notcontains $_ -and $irst -notcontains $_ -and $lan -notcontains $_ })
    $ig=@(Sort-PackagesByArchitecture -InputPackages $ig)
    $ipf=@(Sort-PackagesByArchitecture -InputPackages $ipf)
    $ip=@(Sort-PackagesByArchitecture -InputPackages $ip)
    $irst=@(Sort-PackagesByArchitecture -InputPackages $irst)
    $lan=@(Sort-PackagesByArchitecture -InputPackages $lan)
    $other=@(Sort-PackagesByArchitecture -InputPackages $other)
    $software=@(Sort-PackagesByArchitecture -InputPackages $software)
    return @($ig+$ipf+$ip+$irst+$lan+$other+$software)
}

function Get-PackageArchitectureRank {
    param([Parameter(Mandatory)]$Package)
    $text = ''
    try { $text = "$($Package.Title) $($Package.Version) $($Package.Category) $($Package.DownloadUrl) $($Package.Raw | ConvertTo-Json -Depth 20 -Compress)" } catch { $text = "$($Package.Title) $($Package.Version) $($Package.Category) $($Package.DownloadUrl)" }
    # Explicit architecture markers win over generic/unmarked packages.
    # Architecture priority: x64 first, ARM64 second, x86 third, then
    # packages whose architecture is not explicitly stated. ALL variants are
    # retained; architecture is a priority, not an exclusion filter.
    if ($text -match '(?i)(x64|amd64|ntamd64|64[- ]?bit|win64)') { return 300 }
    if ($text -match '(?i)(arm64|aarch64)') { return 200 }
    if ($text -match '(?i)(x86|i386|i686|ntx86|32[- ]?bit|win32)') { return 100 }
    return 50
}

function Add-PackageArchitectureMetadata {
    param([Parameter(Mandatory)][object[]]$Packages)
    $osArch = Get-OSArchitecturePreference
    $out = New-Object System.Collections.Generic.List[object]
    foreach ($pkg in $Packages) {
        $rank = Get-PackageArchitectureRank -Package $pkg
        $isDriver = Test-PackageLooksLikeDriver -Package $pkg
        $text = "$($pkg.Title) $($pkg.Category) $($pkg.DownloadUrl)"
        $explicitX64 = ($text -match '(?i)(x64|amd64|ntamd64|64[- ]?bit|win64)')
        $explicitArm = ($text -match '(?i)(arm64|aarch64)')
        $explicitX86 = ($text -match '(?i)(x86|i386|i686|ntx86|32[- ]?bit|win32)')
        # IMPORTANT: v19 never excludes a package merely because it is x86 or ARM64.
        # All architecture variants remain available for installation. The rank only
        # controls processing priority: x64 -> ARM64 -> x86 -> neutral/unspecified.
        $target = if($explicitX64){'x64'}elseif($explicitArm){'ARM64'}elseif($explicitX86){'x86'}else{'Neutral/Unspecified'}
        $pkg | Add-Member NoteProperty TargetArchitecture $target -Force
        $pkg | Add-Member NoteProperty ArchitectureRank $rank -Force
        $pkg | Add-Member NoteProperty IsDriverPackage ([bool]$isDriver) -Force
        $pkg | Add-Member NoteProperty ArchitectureOSPreference $osArch -Force
        $out.Add($pkg)
    }
    return $out.ToArray()
}

function Sort-PackagesByArchitecture {
    # v68: never use a parameter named $Packages; PowerShell variable names are case-insensitive.
    param([AllowNull()][object[]]$InputPackages)
    # ALL architecture variants are retained and sorted strictly by priority:
    # x64 first, ARM64 second, x86 third, then neutral/unspecified packages.
    return @($InputPackages | Sort-Object @{Expression={-[int]$_.ArchitectureRank};Descending=$false}, @{Expression={[string]$_.Title};Descending=$false}, @{Expression={ $v=Convert-ToComparableVersion ([string]$_.Version); if($null -eq $v){[version]'0.0'}else{$v} };Descending=$true})
}

function Test-AsusNetworkReady {
    param([int]$Attempts = 12,[int]$DelaySeconds = 15)
    Write-Log "Checking DNS/HTTPS readiness for ASUS before catalog discovery (up to $Attempts attempts)." 'INFO'
    for($i=1;$i -le $Attempts;$i++){
        foreach($hostName in @('rog.asus.com','www.asus.com')){
            try {
                $dns=Resolve-DnsName -Name $hostName -Type A -ErrorAction Stop | Where-Object {$_.IPAddress}
                if($dns){
                    try {
                        $tcp=Test-NetConnection -ComputerName $hostName -Port 443 -InformationLevel Quiet -WarningAction SilentlyContinue
                        if($tcp){ Write-Log "ASUS DNS and TCP/443 are ready for $hostName (attempt $i/$Attempts)." 'OK'; return $true }
                    } catch {}
                }
            } catch {}
        }
        Write-Log "ASUS network/DNS is not ready yet (attempt $i/$Attempts). Waiting $DelaySeconds seconds before retry." 'WARN'
        try { Clear-DnsClientCache -ErrorAction SilentlyContinue } catch {}
        Start-Sleep -Seconds $DelaySeconds
    }
    Write-Log 'ASUS DNS/HTTPS readiness check did not succeed within the retry window. Catalog requests will still be attempted.' 'WARN'
    return $false
}

function Get-AsusOfficialPackages {
    Write-Log 'STAGE 07B - ASUS official full-package discovery (after hardware detection)' 'STEP'
    $apiUrls=@('https://rog.asus.com/support/webapi/product/GetPDDrivers?website=global&model=G635LW&cpu=G635LW&osid=52&systemCode=rog','https://rog.asus.com/support/webapi/product/GetPDDrivers?website=global&model=G635LW&cpu=G635LW&osid=52&systemCode=rog&tag=1','https://www.asus.com/support/api/product.asmx/GetPDDrivers?osid=52&website=global&model=G635LW&cpu=G635LW')
    $response=$null;$usedUrl=$null
    [void](Test-AsusNetworkReady -Attempts 20 -DelaySeconds 15)
    foreach($url in $apiUrls){
        for($attempt=1;$attempt -le 3 -and -not $response;$attempt++){
            try{
                Write-Log "Querying ASUS official driver catalog (attempt $attempt/3): $url"
                $r=Invoke-WebRequest -Uri $url -UseBasicParsing -TimeoutSec 60 -Headers @{'User-Agent'='Mozilla/5.0 (Windows NT 10.0; Win64; x64) ROG-G635LW-Installer-v64';'Accept'='application/json,text/plain,*/*';'Referer'='https://rog.asus.com/support/'}
                if($r.StatusCode -eq 200 -and $r.Content){$response=$r.Content;$usedUrl=$url;Write-Log 'ASUS official driver catalog response received.' 'OK';break}
            }catch{
                Write-Log "ASUS catalog endpoint failed: $($_.Exception.Message)" 'WARN'
                if($attempt -lt 3){ Start-Sleep -Seconds 10; try { Clear-DnsClientCache -ErrorAction SilentlyContinue } catch {} }
            }
        }
        if($response){break}
    }
    if(-not $response){Write-Log 'ASUS catalog response remained unavailable after all endpoint retries. No ASUS package checkpoint is advanced; the next v35 invocation should retry discovery.' 'WARN';return @()}
    $jsonText=$response.Trim();if($jsonText -match '^\s*[^(]+\((.*)\)\s*;?\s*$'){$jsonText=$Matches[1]};try{$json=$jsonText|ConvertFrom-Json}catch{Write-Log "ASUS catalog response was not valid JSON: $($_.Exception.Message)" 'WARN';return @()}
    $packages=New-Object System.Collections.Generic.List[object]
    try{foreach($group in @($json.Result.Obj)){$category=[string]$group.Name;foreach($file in @($group.Files)){$url=$null;try{$url=[string]$file.DownloadUrl.Global}catch{};if(-not$url){try{$url=[string]$file.DownloadUrl}catch{}};if($url -and $url -match '^https?://'){$packages.Add([pscustomobject]@{Category=$category;Title=[string]$file.Title;Version=([string]$file.Version).TrimStart('V');ReleaseDate=[string]$file.ReleaseDate;DownloadUrl=$url;SHA256=[string]$file.SHA256;Raw=$file;LocalPath='';DownloadStatus='Pending';InstallStatus='Pending'})}}}}catch{Write-Log "ASUS Result.Obj/Files parser failed: $($_.Exception.Message)" 'WARN'}
    if($packages.Count -eq 0){$packages=@(Find-AsusDownloadObjects -Node $json|ForEach-Object{$_|Add-Member NoteProperty Category 'ASUS' -PassThru|Add-Member NoteProperty LocalPath '' -PassThru|Add-Member NoteProperty DownloadStatus 'Pending' -PassThru|Add-Member NoteProperty InstallStatus 'Pending' -PassThru})}
    $packages=@($packages|Where-Object{$t="$($_.Title) $($_.DownloadUrl) $($_.Category)";$t -notmatch '(?i)\bBIOS\b|\bFirmware\b|Manual|User.?Guide|Service.?Guide|Certificate|Wallpaper|eSupport'})
    # v15 IMPORTANT: do NOT collapse packages by Category|Title. ASUS can publish
    # multiple distinct installers with similar titles (different devices, revisions,
    # architectures, or release versions). v10/v12 could therefore create gaps such as
    # 002/004. Keep every distinct installer and only remove exact duplicate catalog rows.
    $seen=@{}
    $lossless=New-Object System.Collections.Generic.List[object]
    foreach($pkg in $packages){
        $sig=("{0}|{1}|{2}|{3}|{4}" -f [string]$pkg.Category,[string]$pkg.Title,[string]$pkg.Version,[string]$pkg.DownloadUrl,[string]$pkg.SHA256)
        if(-not $seen.ContainsKey($sig)){ $seen[$sig]=$true; $lossless.Add($pkg) }
    }
    $packages=@($lossless.ToArray())
    $packages=@(Add-PackageArchitectureMetadata -Packages $packages)
    # Latest-only policy: newest applicable version per logical ASUS driver/software target
    # is selected before the global download phase. Alternate hardware applicability is still
    # checked separately before installation; no generic Intel package replaces ASUS OEM content.
    $catalogDriverPackages=@($packages | Where-Object { Test-PackageLooksLikeDriver -Package $_ })
    $catalogNonDriverPackages=@($packages | Where-Object { -not (Test-PackageLooksLikeDriver -Package $_) })
    $latestDriverPackages=@(Select-BestAsusPackageCandidates -Packages $catalogDriverPackages)
    # Apply newest-version selection to repeated non-driver utilities/apps as well.
    # This prevents old Virtual Assistant and System Control Interface releases being downloaded alongside newer versions.
    $latestNonDriverPackages=@(Select-BestAsusPackageCandidates -Packages $catalogNonDriverPackages)
    Write-Log "LATEST-ONLY ASUS DRIVER POLICY: $($catalogDriverPackages.Count) candidates reduced to $($latestDriverPackages.Count) newest logical driver targets; $($catalogDriverPackages.Count - $latestDriverPackages.Count) older/duplicate driver candidates suppressed." 'OK'
    Write-Log "LATEST-ONLY ASUS SOFTWARE POLICY: $($catalogNonDriverPackages.Count) candidates reduced to $($latestNonDriverPackages.Count) newest logical software targets; $($catalogNonDriverPackages.Count - $latestNonDriverPackages.Count) older/duplicate software candidates suppressed." 'OK'
    $packages=@($latestDriverPackages + $latestNonDriverPackages)
    $packages=@(Sort-PackagesByArchitecture -InputPackages $packages)
    Write-Log "ASUS catalog parser committed $($packages.Count) package objects after architecture filtering/priority." 'INFO'
    if($packages.Count -eq 0){Write-Log 'ASUS catalog contained no current Windows package installer URLs after filtering.' 'WARN';return @()}
    Write-Log "ASUS catalog yielded $($packages.Count) selected full-package targets after excluding BIOS/firmware/documentation and suppressing older revisions of repeated logical targets." 'OK'
    $realtekCatalog=@($packages | Where-Object { "$($_.Category) $($_.Title)" -match '(?i)Realtek.*LAN|LAN Driver|RTL8111H|RTL8125D' })
    $irstCatalog=@($packages | Where-Object { "$($_.Category) $($_.Title)" -match '(?i)Intel.*Rapid Storage|\bIRST\b|Rapid Storage|\bRST\b|VMD|Volume Management' })
    $ipfCatalog=@($packages | Where-Object { "$($_.Category) $($_.Title)" -match '(?i)Innovation Platform Framework|\bIPF\b' })
    $intelGraphicsCatalog=@($packages | Where-Object { "$($_.Category) $($_.Title) $($_.DownloadUrl)" -match '(?i)Intel.*Graphic.*driver|Graphic_ROG_Intel|Graphic_DCH_ROG_Intel' -and "$($_.Title) $($_.DownloadUrl)" -notmatch '(?i)Command\s*Center|Graphics\s*Software' })
    if($intelGraphicsCatalog.Count -gt 0){
        $intelGraphicsSummary=@($intelGraphicsCatalog | ForEach-Object { "$($_.Title) $($_.Version) [$([IO.Path]::GetFileName(([uri]$_.DownloadUrl).AbsolutePath))]" }) -join '; '
        Write-Log "INTEL ONBOARD VGA PACKAGE: retained $($intelGraphicsCatalog.Count) official ASUS Intel graphics driver candidate(s): $intelGraphicsSummary. The newest selected applicable candidate will be downloaded before dependent graphics companion apps." 'OK'
    } else {
        Write-Log 'INTEL ONBOARD VGA PACKAGE WARNING: the ASUS catalog did not return an Intel onboard graphics driver candidate matching Intel Graphic driver / Graphic_ROG_Intel. The package was not fabricated; verify the official G635LW catalog response.' 'WARN'
    }
    $auditLevel=if($realtekCatalog.Count -gt 0 -and $irstCatalog.Count -gt 0){'OK'}else{'WARN'}
    Write-Log "PRIMARY ASUS CATALOG AUDIT: Realtek LAN candidates=$($realtekCatalog.Count); Intel IRST/VMD candidates=$($irstCatalog.Count); Intel IPF candidates=$($ipfCatalog.Count). IPF is checked by the dedicated compatible-ASUS dependency checkpoint." $auditLevel
    if($ipfCatalog.Count -eq 0){Write-Log 'The primary G635LW catalog does not expose IPF; the dedicated checkpoint will query compatible official ASUS catalogs and block XTU if none provides a matching package.' 'INFO'}
    if($realtekCatalog.Count -eq 0){Write-Log 'CRITICAL: ASUS catalog did not expose a Realtek LAN package. The component remains uncovered by the ASUS catalog; the later official manufacturer lookup may find a matching package. Automatic Windows Update is suppressed by policy, so Windows Update is not used as a driver fallback.' 'ERROR'}
    if($irstCatalog.Count -eq 0){Write-Log 'CRITICAL: ASUS catalog did not expose an Intel Rapid Storage package. The component remains uncovered by the ASUS catalog; the later official manufacturer lookup may find a matching package. Automatic Windows Update is suppressed by policy, so Windows Update is not used as a driver fallback.' 'ERROR'}
    Write-Log "ASUS catalog source used: $usedUrl" 'INFO'
    return $packages
}
function Test-AsusPackageAssociation {
    param(
        [Parameter(Mandatory)]$Package,
        [Parameter(Mandatory)]$Devices
    )

    $text = "$($Package.Title) $($Package.Version)"

    # Strong device/vendor/package keywords. These are deliberately conservative.
    $keywords = @(
        'NVIDIA','Intel','Realtek','ASUS','ROG','Bluetooth','Wireless','WLAN','LAN',
        'Ethernet','Audio','SST','Smart Sound','Graphics','Graphic','Display','VPU',
        'TouchPad','Touchpad','NumberPad','Camera','Webcam','IR','Chipset','Serial IO',
        'GPIO','SPI','I2C','UART','RST','Rapid Storage','MEI','Management Engine',
        'Dolby','Microsoft Effect Pack','MEP','Thunderbolt','USB','Card Reader',
        'Precision TouchPad','System Control Interface','Armoury Crate','MyASUS','GlideX'
    )

    $keywordHit = $false
    foreach ($k in $keywords) {
        if ($text -match [regex]::Escape($k)) { $keywordHit = $true; break }
    }

    if (-not $keywordHit) { return $false }

    # If ASUS exposes device-list metadata in the package object, use it.
    $rawText = ''
    try { $rawText = ($Package.Raw | ConvertTo-Json -Depth 20 -Compress) } catch {}

    if ($rawText) {
        $deviceNames = @($Devices | ForEach-Object { "$($_.Name) $($_.Manufacturer)" })

        # A package explicitly naming a device/vendor is accepted.
        foreach ($d in $deviceNames) {
            $parts = @($d -split '[\s\(\),/]+') | Where-Object { $_.Length -ge 4 }
            $hits = 0
            foreach ($part in $parts) {
                if ($rawText -match [regex]::Escape($part)) { $hits++ }
                if ($hits -ge 2) { return $true }
            }
        }

        # Generic model-specific packages from ASUS are also valid.
        if ($rawText -match '(?i)G635LW|ROG STRIX SCAR 16|ARL-H|ArrowLake HX') {
            return $true
        }
    }

    # If no device-list metadata is exposed by the API, retain the package because
    # it came from the official G635LW model catalog and matches a hardware/software class.
    return $true
}

function Get-PnPInstallCheckpoint {
    if($script:PnPInstallCheckpoint){return $script:PnPInstallCheckpoint}
    $boot=Get-BootMarker
    $checkpoint=$null
    if(Test-Path -LiteralPath $script:PnPInstallCheckpointFile){
        try{$checkpoint=Get-Content -LiteralPath $script:PnPInstallCheckpointFile -Raw -ErrorAction Stop|ConvertFrom-Json}catch{
            Write-Log "PnP ProgramData checkpoint is unreadable; preserving it and starting a safe new checkpoint. $($_.Exception.Message)" 'ERROR'
            try{Copy-Item -LiteralPath $script:PnPInstallCheckpointFile -Destination ($script:PnPInstallCheckpointFile+'.corrupt') -Force -ErrorAction SilentlyContinue}catch{}
        }
    }
    if(-not $checkpoint -or [string]$checkpoint.Schema -ne 'v94.23-pnp-device-install'){
        $checkpoint=[pscustomobject]@{Schema='v94.23-pnp-device-install';Mode='uPNPDevicesInstall';BootMarker=$boot;PackagesSinceReboot=0;RebootPending=$false;Status='Initialized';Current=$null;QueuedAsusPackages=@();ManufacturerPackages=@();ManufacturerUtilityPackages=@();CompletedPackages=@();ForceCompletedPackages=@();ForceRunId='';Failures=@();DeviceSetFingerprint='';PackageQueueFingerprint='';ManufacturerQueueFingerprint='';ManufacturerUtilityQueueFingerprint='';DownloadMarkerPath='';DownloadMarkerSHA256='';ReconciliationReport='';ReconciliationReportSHA256='';Updated=(Get-Date).ToString('o')}
    }else{
        if($null -eq $checkpoint.PSObject.Properties['CompletedPackages']){$checkpoint|Add-Member -MemberType NoteProperty -Name CompletedPackages -Value @() -Force}
        if($null -eq $checkpoint.PSObject.Properties['Failures']){$checkpoint|Add-Member -MemberType NoteProperty -Name Failures -Value @() -Force}
        if($null -eq $checkpoint.PSObject.Properties['QueuedAsusPackages']){$checkpoint|Add-Member -MemberType NoteProperty -Name QueuedAsusPackages -Value @() -Force}
        if($null -eq $checkpoint.PSObject.Properties['ManufacturerPackages']){$checkpoint|Add-Member -MemberType NoteProperty -Name ManufacturerPackages -Value @() -Force}
        if($null -eq $checkpoint.PSObject.Properties['ManufacturerUtilityPackages']){$checkpoint|Add-Member -MemberType NoteProperty -Name ManufacturerUtilityPackages -Value @() -Force}
        if($null -eq $checkpoint.PSObject.Properties['ForceCompletedPackages']){$checkpoint|Add-Member -MemberType NoteProperty -Name ForceCompletedPackages -Value @() -Force}
        if($null -eq $checkpoint.PSObject.Properties['ForceRunId']){$checkpoint|Add-Member -MemberType NoteProperty -Name ForceRunId -Value '' -Force}
        if($null -eq $checkpoint.PSObject.Properties['PackagesSinceReboot']){$checkpoint|Add-Member -MemberType NoteProperty -Name PackagesSinceReboot -Value 0 -Force}
        # Checkpoints written by the first v94.23 PnP build predate these fingerprint/marker
        # fields. Add them before Save-PnPInstallPackageQueue assigns values, preserving the
        # already-downloaded queue rather than forcing a destructive reset or restart.
        if($null -eq $checkpoint.PSObject.Properties['DeviceSetFingerprint']){$checkpoint|Add-Member -MemberType NoteProperty -Name DeviceSetFingerprint -Value '' -Force}
        if($null -eq $checkpoint.PSObject.Properties['PackageQueueFingerprint']){$checkpoint|Add-Member -MemberType NoteProperty -Name PackageQueueFingerprint -Value '' -Force}
        if($null -eq $checkpoint.PSObject.Properties['ManufacturerQueueFingerprint']){$checkpoint|Add-Member -MemberType NoteProperty -Name ManufacturerQueueFingerprint -Value '' -Force}
        if($null -eq $checkpoint.PSObject.Properties['ManufacturerUtilityQueueFingerprint']){$checkpoint|Add-Member -MemberType NoteProperty -Name ManufacturerUtilityQueueFingerprint -Value '' -Force}
        if($null -eq $checkpoint.PSObject.Properties['DownloadMarkerPath']){$checkpoint|Add-Member -MemberType NoteProperty -Name DownloadMarkerPath -Value '' -Force}
        if($null -eq $checkpoint.PSObject.Properties['DownloadMarkerSHA256']){$checkpoint|Add-Member -MemberType NoteProperty -Name DownloadMarkerSHA256 -Value '' -Force}
        if($null -eq $checkpoint.PSObject.Properties['ReconciliationReport']){$checkpoint|Add-Member -MemberType NoteProperty -Name ReconciliationReport -Value '' -Force}
        if($null -eq $checkpoint.PSObject.Properties['ReconciliationReportSHA256']){$checkpoint|Add-Member -MemberType NoteProperty -Name ReconciliationReportSHA256 -Value '' -Force}
        if([string]$checkpoint.BootMarker -ne $boot){
            Write-Log "PnP install checkpoint detected a completed Windows boot change. Resuming after $([int]$checkpoint.PackagesSinceReboot) successful package install(s)." 'OK'
            $checkpoint.BootMarker=$boot;$checkpoint.PackagesSinceReboot=0;$checkpoint.RebootPending=$false;$checkpoint.Status='ResumingAfterReboot'
        }
    }
    $script:PnPInstallCheckpoint=$checkpoint
    [void](Save-PnPInstallCheckpoint -Checkpoint $checkpoint)
    return $checkpoint
}

function Save-PnPInstallCheckpoint {
    param([Parameter(Mandatory)]$Checkpoint)
    try{
        $Checkpoint.Updated=(Get-Date).ToString('o')
        $parent=Split-Path -Parent $script:PnPInstallCheckpointFile
        New-Item -ItemType Directory -Force -Path $parent -ErrorAction Stop|Out-Null
        $temporary=$script:PnPInstallCheckpointFile+'.tmp'
        ConvertTo-Json -InputObject $Checkpoint -Depth 32|Set-Content -LiteralPath $temporary -Encoding UTF8 -ErrorAction Stop
        Move-Item -LiteralPath $temporary -Destination $script:PnPInstallCheckpointFile -Force -ErrorAction Stop
        return $true
    }catch{
        $script:PnPInstallCheckpointWriteFailure=$true
        Write-Log "Could not save the PnP install checkpoint in ProgramData '$script:PnPInstallCheckpointFile': $($_.Exception.Message)" 'ERROR'
        return $false
    }
}

function Test-PnPInstallCheckpointCompleted {
    param([Parameter(Mandatory)][string]$Path)
    if(-not $script:UPnPDevicesInstall -or -not (Test-Path -LiteralPath $Path -PathType Leaf)){return $false}
    try{
        $hash=(Get-FileHash -LiteralPath $Path -Algorithm SHA256 -ErrorAction Stop).Hash.ToUpperInvariant()
        $checkpoint=Get-PnPInstallCheckpoint
        if($script:ForceOfflineInstall -and $script:PnPForceRunId){return (@($checkpoint.ForceCompletedPackages|Where-Object{[string]$_.RunId -eq $script:PnPForceRunId -and [string]$_.Fingerprint -eq $hash}).Count -gt 0)}
        return (@($checkpoint.CompletedPackages|Where-Object{[string]$_.Fingerprint -eq $hash}).Count -gt 0)
    }catch{Write-Log "Could not compare '$Path' with the PnP install checkpoint: $($_.Exception.Message)" 'WARN';return $false}
}

function Register-PnPInstallCompletion {
    param(
        [Parameter(Mandatory)][string]$Label,
        [Parameter(Mandatory)][string]$Path,
        [string]$SourceArchivePath='',
        [string]$Version='',
        [int]$ExitCode=0
    )
    if(-not $script:UPnPDevicesInstall){return [pscustomobject]@{Recorded=$false;BatchRebootRequired=$false}}
    $checkpoint=Get-PnPInstallCheckpoint
    try{$hash=(Get-FileHash -LiteralPath $Path -Algorithm SHA256 -ErrorAction Stop).Hash.ToUpperInvariant()}catch{Write-Log "Cannot checkpoint installed payload '$Path': $($_.Exception.Message)" 'ERROR';$script:PnPInstallCheckpointWriteFailure=$true;return [pscustomobject]@{Recorded=$false;BatchRebootRequired=$false}}
    if($script:ForceOfflineInstall -and $script:PnPForceRunId){
        if(@($checkpoint.ForceCompletedPackages|Where-Object{[string]$_.RunId -eq $script:PnPForceRunId -and [string]$_.Fingerprint -eq $hash}).Count -gt 0){return [pscustomobject]@{Recorded=$false;BatchRebootRequired=[bool]$checkpoint.RebootPending}}
    }elseif(@($checkpoint.CompletedPackages|Where-Object{[string]$_.Fingerprint -eq $hash}).Count -gt 0){return [pscustomobject]@{Recorded=$false;BatchRebootRequired=[bool]$checkpoint.RebootPending}}
    $entry=[pscustomobject]@{Fingerprint=$hash;Label=$Label;Version=$Version;InstalledFile=$Path;SourceArchivePath=if($SourceArchivePath){$SourceArchivePath}else{$Path};SHA256=$hash;ExitCode=$ExitCode;InstalledAt=(Get-Date).ToString('o')}
    if(@($checkpoint.CompletedPackages|Where-Object{[string]$_.Fingerprint -eq $hash}).Count -eq 0){$checkpoint.CompletedPackages=@($checkpoint.CompletedPackages)+$entry}
    if($script:ForceOfflineInstall -and $script:PnPForceRunId){
        $forceEntry=[pscustomobject]@{RunId=$script:PnPForceRunId;Fingerprint=$hash;Label=$Label;Version=$Version;InstalledFile=$Path;InstalledAt=(Get-Date).ToString('o')}
        $checkpoint.ForceCompletedPackages=@(@($checkpoint.ForceCompletedPackages|Where-Object{ -not ([string]$_.RunId -eq $script:PnPForceRunId -and [string]$_.Fingerprint -eq $hash)})+$forceEntry)
    }
    $checkpoint.Failures=@($checkpoint.Failures|Where-Object{([string]$_.Fingerprint -ne $hash) -and ([string]$_.Label -ne $Label)})
    $checkpoint.Current=$entry
    $checkpoint.PackagesSinceReboot=[int]$checkpoint.PackagesSinceReboot+1
    $checkpoint.Status='PackageInstalled'
    $checkpoint.RebootPending=([int]$checkpoint.PackagesSinceReboot -ge $MaxPackagesBetweenReboots)
    $script:PnPInstallBatchRebootRequired=[bool]$checkpoint.RebootPending
    [void](Save-PnPInstallCheckpoint -Checkpoint $checkpoint)
    Write-Log "PnP install checkpoint: '$Label' recorded in ProgramData ($($checkpoint.PackagesSinceReboot)/$MaxPackagesBetweenReboots successful package installs since boot)." 'OK'
    return [pscustomobject]@{Recorded=$true;BatchRebootRequired=[bool]$checkpoint.RebootPending}
}

function Register-PnPInstallFailure {
    param([string]$Label,[string]$Path,[string]$Reason,[object]$ExitCode=$null)
    if(-not $script:UPnPDevicesInstall){return}
    $checkpoint=Get-PnPInstallCheckpoint
    $hash=''
    try{if($Path -and (Test-Path -LiteralPath $Path -PathType Leaf)){$hash=(Get-FileHash -LiteralPath $Path -Algorithm SHA256 -ErrorAction Stop).Hash.ToUpperInvariant()}}catch{}
    $row=[pscustomobject]@{Fingerprint=$hash;Label=$Label;Path=$Path;Reason=$Reason;ExitCode=$ExitCode;FailedAt=(Get-Date).ToString('o')}
    $checkpoint.Failures=@(@($checkpoint.Failures|Where-Object{-not ($hash -and [string]$_.Fingerprint -eq $hash)})+$row)
    $checkpoint.Status='PackageInstallIncomplete'
    [void](Save-PnPInstallCheckpoint -Checkpoint $checkpoint)
    [void]$script:PnPInstallFailures.Add($row)
}

function Test-PnPBatchRebootPending {
    if(-not $script:UPnPDevicesInstall){return $false}
    $checkpoint=Get-PnPInstallCheckpoint
    if(-not [bool]$checkpoint.RebootPending){return $false}
    [void](Invoke-PnPBatchRestart)
    return $true
}

function Set-PnPInstallCheckpointCurrent {
    param([string]$Status,[string]$Label,[string]$Path,[string]$SourceArchivePath='',[string]$Version='')
    if(-not $script:UPnPDevicesInstall){return}
    $checkpoint=Get-PnPInstallCheckpoint
    $hash=''
    try{if(Test-Path -LiteralPath $Path -PathType Leaf){$hash=(Get-FileHash -LiteralPath $Path -Algorithm SHA256 -ErrorAction Stop).Hash.ToUpperInvariant()}}catch{}
    $checkpoint.Status=$Status
    $checkpoint.Current=[pscustomobject]@{Label=$Label;Version=$Version;Status=$Status;InstalledFile=$Path;SourceArchivePath=if($SourceArchivePath){$SourceArchivePath}else{$Path};SHA256=$hash;Updated=(Get-Date).ToString('o')}
    [void](Save-PnPInstallCheckpoint -Checkpoint $checkpoint)
}

function Save-PnPInstallPackageQueue {
    param([Parameter(Mandatory)]$Packages)
    $checkpoint=Get-PnPInstallCheckpoint
    try{$checkpoint.QueuedAsusPackages=ConvertTo-PnPPackageQueueArray -Queue $Packages}catch{Write-Log "Could not normalize the downloaded ASUS PnP package queue: $($_.Exception.Message)" 'ERROR';$script:PnPInstallCheckpointWriteFailure=$true;return $false}
    $checkpoint.DeviceSetFingerprint=Get-PnPDeviceSetFingerprint -Devices @($script:CurrentLiveDevices)
    $checkpoint.PackageQueueFingerprint=Get-PnPAsusQueueFingerprint -Packages @($Packages)
    $checkpoint.ManufacturerQueueFingerprint=Get-PnPManufacturerQueueFingerprint -Packages @($checkpoint.ManufacturerPackages)
    $checkpoint.ManufacturerUtilityQueueFingerprint=Get-PnPManufacturerUtilityQueueFingerprint -Packages @($checkpoint.ManufacturerUtilityPackages)
    $marker=Join-Path $DownloadRoot 'ALL-CONTENT-DOWNLOAD-COMPLETE.json'
    $checkpoint.DownloadMarkerPath=$marker
    try{$checkpoint.DownloadMarkerSHA256=(Get-FileHash -LiteralPath $marker -Algorithm SHA256 -ErrorAction Stop).Hash.ToUpperInvariant()}catch{$checkpoint.DownloadMarkerSHA256=''}
    try{$markerData=Get-Content -LiteralPath $marker -Raw -ErrorAction Stop|ConvertFrom-Json;$checkpoint.ReconciliationReport=[string]$markerData.ReconciliationReport}catch{$checkpoint.ReconciliationReport=''}
    try{$checkpoint.ReconciliationReportSHA256=(Get-FileHash -LiteralPath ([string]$checkpoint.ReconciliationReport) -Algorithm SHA256 -ErrorAction Stop).Hash.ToUpperInvariant()}catch{$checkpoint.ReconciliationReportSHA256=''}
    $checkpoint.Status='DownloadVerified-QueueSaved'
    return [bool](Save-PnPInstallCheckpoint -Checkpoint $checkpoint)
}

function Get-PnPDeviceSetFingerprint {
    param([object[]]$Devices=@())
    $rows=@($Devices|Where-Object{$_}|ForEach-Object{('{0}|{1}' -f [string]$_.PNPDeviceID,[string]$_.Name)}|Sort-Object -Unique)
    $text=$rows -join "`n"
    $sha=[Security.Cryptography.SHA256]::Create()
    try{return [BitConverter]::ToString($sha.ComputeHash([Text.Encoding]::UTF8.GetBytes($text))).Replace('-','')}
    finally{$sha.Dispose()}
}

function Get-PnPAsusQueueFingerprint {
    param([object[]]$Packages=@())
    $queueItems=ConvertTo-PnPPackageQueueArray -Queue $Packages
    $rows=@($queueItems|Where-Object{$_}|ForEach-Object{('{0}|{1}|{2}' -f [string]$_.Title,[string]$_.Version,[string]$_.DownloadUrl)}|Sort-Object -Unique)
    $text=$rows -join "`n"
    $sha=[Security.Cryptography.SHA256]::Create()
    try{return [BitConverter]::ToString($sha.ComputeHash([Text.Encoding]::UTF8.GetBytes($text))).Replace('-','')}
    finally{$sha.Dispose()}
}

function ConvertTo-PnPPackageQueueArray {
    param([AllowNull()][object]$Queue)
    $items=New-Object 'System.Collections.Generic.List[object]'
    $pending=New-Object 'System.Collections.Generic.Queue[object]'
    if($null -ne $Queue){$pending.Enqueue($Queue)}
    while($pending.Count -gt 0){
        $item=$pending.Dequeue()
        if($null -eq $item){continue}
        $valueProperty=$item.PSObject.Properties['Value']
        $countProperty=$item.PSObject.Properties['Count']
        $titleProperty=$item.PSObject.Properties['Title']
        if($valueProperty -and $countProperty -and -not $titleProperty){
            if($null -ne $valueProperty.Value){$pending.Enqueue($valueProperty.Value)}
            continue
        }
        if($item -is [System.Collections.IEnumerable] -and $item -isnot [string] -and $item -isnot [System.Collections.IDictionary]){
            foreach($child in $item){if($null -ne $child){$pending.Enqueue($child)}}
            continue
        }
        $items.Add($item)
    }
    return ,$items.ToArray()
}

function Get-PnPManufacturerQueueFingerprint {
    param([object[]]$Packages=@())
    $rows=@($Packages|Where-Object{$_}|ForEach-Object{('{0}|{1}|{2}|{3}|{4}' -f [string]$_.Key,[string]$_.URI,[string]$_.Version,[string]$_.Path,[string]$_.SHA256)}|Sort-Object -Unique)
    $text=$rows -join "`n"
    $sha=[Security.Cryptography.SHA256]::Create()
    try{return [BitConverter]::ToString($sha.ComputeHash([Text.Encoding]::UTF8.GetBytes($text))).Replace('-','')}
    finally{$sha.Dispose()}
}

function Get-PnPManufacturerUtilityQueueFingerprint {
    param([object[]]$Packages=@())
    $rows=@($Packages|Where-Object{$_}|ForEach-Object{('{0}|{1}|{2}|{3}|{4}|{5}' -f [string]$_.Key,[string]$_.URI,[string]$_.Version,[string]$_.Path,[string]$_.SHA256,[string]$_.Label)}|Sort-Object -Unique)
    $text=$rows -join "`n"
    $sha=[Security.Cryptography.SHA256]::Create()
    try{return [BitConverter]::ToString($sha.ComputeHash([Text.Encoding]::UTF8.GetBytes($text))).Replace('-','')}
    finally{$sha.Dispose()}
}

function Save-PnPManufacturerQueueItem {
    param([Parameter(Mandatory)]$Device,[Parameter(Mandatory)]$Profile,[Parameter(Mandatory)][string]$Uri,[Parameter(Mandatory)]$Metadata,[Parameter(Mandatory)][string]$Path)
    if(-not $script:UPnPDevicesInstall -or -not $script:DownloadAllContentMode){return}
    try{$hash=(Get-FileHash -LiteralPath $Path -Algorithm SHA256 -ErrorAction Stop).Hash.ToUpperInvariant()}catch{return}
    $key="$([string]$Profile.Vendor)|$([string]$Profile.Family)|$([string]$Profile.PageUrl)|$([string]$Device.PNPDeviceID)"
    $entry=[pscustomobject]@{Key=$key;DeviceId=[string]$Device.PNPDeviceID;DeviceName=[string]$Device.Name;Vendor=[string]$Profile.Vendor;Family=[string]$Profile.Family;PageUrl=[string]$Profile.PageUrl;URI=$Uri;Version=[string]$Metadata.Version;ReleaseDate=$Metadata.ReleaseDate;Path=$Path;SHA256=$hash;HardwareIds=@(Get-DeviceHardwareIds -Device $Device);SavedAt=(Get-Date).ToString('o')}
    $checkpoint=Get-PnPInstallCheckpoint
    $checkpoint.ManufacturerPackages=@(@($checkpoint.ManufacturerPackages|Where-Object{[string]$_.Key -ne $key})+$entry)
    [void](Save-PnPInstallCheckpoint -Checkpoint $checkpoint)
}

function Save-PnPDeviceUtilityQueueItem {
    param([Parameter(Mandatory)]$Device,[Parameter(Mandatory)]$Job,[Parameter(Mandatory)][string]$Uri,[Parameter(Mandatory)][string]$Path)
    if(-not $script:UPnPDevicesInstall -or -not $script:DownloadAllContentMode){return}
    try{$hash=(Get-FileHash -LiteralPath $Path -Algorithm SHA256 -ErrorAction Stop).Hash.ToUpperInvariant()}catch{return}
    $key="$([string]$Job.Key)|$([string]$Device.PNPDeviceID)"
    $version=Get-ArchiveVersionToken -Text "$([string]$Job.Label) $Path $Uri"
    $entry=[pscustomobject]@{Key=$key;DeviceId=[string]$Device.PNPDeviceID;DeviceName=[string]$Device.Name;Label=[string]$Job.Label;URI=$Uri;Version=[string]$version;Path=$Path;SHA256=$hash;Arguments=[string]$Job.Args;SavedAt=(Get-Date).ToString('o')}
    $checkpoint=Get-PnPInstallCheckpoint
    $checkpoint.ManufacturerUtilityPackages=@(@($checkpoint.ManufacturerUtilityPackages|Where-Object{[string]$_.Key -ne $key})+$entry)
    [void](Save-PnPInstallCheckpoint -Checkpoint $checkpoint)
}

function Test-PnPOfflineQueueReady {
    param([object[]]$Devices=@(),[object[]]$Packages=@())
    if(-not $script:UPnPDevicesInstall){return $false}
    $checkpoint=Get-PnPInstallCheckpoint
    if([string]$checkpoint.Status -eq 'Completed' -or -not [string]$checkpoint.DeviceSetFingerprint -or -not [string]$checkpoint.PackageQueueFingerprint){return $false}
    if([string]$checkpoint.DeviceSetFingerprint -ne (Get-PnPDeviceSetFingerprint -Devices $Devices)){return $false}
    if([string]$checkpoint.PackageQueueFingerprint -ne (Get-PnPAsusQueueFingerprint -Packages $Packages)){return $false}
    if([string]$checkpoint.ManufacturerQueueFingerprint -ne (Get-PnPManufacturerQueueFingerprint -Packages @($checkpoint.ManufacturerPackages))){return $false}
    if([string]$checkpoint.ManufacturerUtilityQueueFingerprint -ne (Get-PnPManufacturerUtilityQueueFingerprint -Packages @($checkpoint.ManufacturerUtilityPackages))){return $false}
    foreach($offlinePackage in @($checkpoint.ManufacturerPackages)){
        if(-not (Test-Path -LiteralPath ([string]$offlinePackage.Path) -PathType Leaf)){return $false}
        try{if((Get-FileHash -LiteralPath ([string]$offlinePackage.Path) -Algorithm SHA256 -ErrorAction Stop).Hash.ToUpperInvariant() -ne [string]$offlinePackage.SHA256){return $false}}catch{return $false}
    }
    foreach($offlineUtility in @($checkpoint.ManufacturerUtilityPackages)){
        if(-not (Test-Path -LiteralPath ([string]$offlineUtility.Path) -PathType Leaf)){return $false}
        try{if((Get-FileHash -LiteralPath ([string]$offlineUtility.Path) -Algorithm SHA256 -ErrorAction Stop).Hash.ToUpperInvariant() -ne [string]$offlineUtility.SHA256){return $false}}catch{return $false}
    }
    $marker=[string]$checkpoint.DownloadMarkerPath
    $report=[string]$checkpoint.ReconciliationReport
    if(-not (Test-Path -LiteralPath $marker -PathType Leaf) -or -not (Test-Path -LiteralPath $report -PathType Leaf)){return $false}
    try{
        $markerHash=(Get-FileHash -LiteralPath $marker -Algorithm SHA256 -ErrorAction Stop).Hash.ToUpperInvariant()
        $reportHash=(Get-FileHash -LiteralPath $report -Algorithm SHA256 -ErrorAction Stop).Hash.ToUpperInvariant()
        if($markerHash -ne [string]$checkpoint.DownloadMarkerSHA256 -or $reportHash -ne [string]$checkpoint.ReconciliationReportSHA256){return $false}
        $markerData=Get-Content -LiteralPath $marker -Raw -ErrorAction Stop|ConvertFrom-Json
        $reportData=Get-Content -LiteralPath $report -Raw -ErrorAction Stop|ConvertFrom-Json
        if([string]$markerData.Schema -ne $script:ContentCatalogSchema -or [string]$reportData.Schema -ne $script:ContentCatalogSchema -or $reportData.Passed -ne $true){return $false}
        $script:AllContentDownloadMarker=$marker
        return $true
    }catch{Write-Log "Saved PnP offline queue validation failed; the global download gate will run again. $($_.Exception.Message)" 'WARN';return $false}
}

function Invoke-PnPBatchRestart {
    param([string]$Reason='five successful package installs')
    if(-not $script:UPnPDevicesInstall){return $false}
    $checkpoint=Get-PnPInstallCheckpoint
    if(-not [bool]$checkpoint.RebootPending){return $false}
    $checkpoint.Status='RebootPending-ResumeAfterLogon'
    [void](Save-PnPInstallCheckpoint -Checkpoint $checkpoint)
    if(-not (Register-LogonResumeTask -RunMode 'uPNPDevicesInstall')){
        $resumeCommand='-uPNPDevicesInstall -Resume';if($script:ForceOfflineInstall){$resumeCommand+=' -Force'}
        Write-Log "PnP reboot checkpoint ($Reason) is saved, but the elevated resume task could not be registered. No restart was issued; resolve the task error and rerun $resumeCommand after reboot." 'ERROR'
        return $false
    }
    try{
        $resumeCommand='-uPNPDevicesInstall -Resume';if($script:ForceOfflineInstall){$resumeCommand+=' -Force'}
        Write-Log "PnP reboot checkpoint ($Reason) is saved in ProgramData. Restarting Windows now; the one-shot elevated task will resume $resumeCommand at the next interactive logon." 'WARN'
        Restart-Computer -Force -ErrorAction Stop
        exit 0
    }catch{
        Write-Log "Automatic restart failed at the PnP reboot checkpoint ($Reason): $($_.Exception.Message). The checkpoint and elevated resume task remain in place." 'ERROR'
        return $false
    }
}

function Invoke-UnattendedInstaller {
    param(
        [Parameter(Mandatory)][string]$Label,
        [Parameter(Mandatory)][string]$Path,
        [object]$Arguments=@(),
        [string]$Mode='Auto',
        [string]$WorkingDirectory='',
        [string]$SourceArchivePath='',
        [string]$Version=''
    )
    if($script:UPnPDevicesInstall){
        $checkpoint=Get-PnPInstallCheckpoint
        if($script:PnPInstallCheckpointWriteFailure){return [pscustomobject]@{Launched=$false;Installed=$false;ExitCode=$null;Skipped=$true;Reason='PnPCheckpointWriteFailure'}}
        if([bool]$checkpoint.RebootPending){$script:PnPInstallBatchRebootRequired=$true;return [pscustomobject]@{Launched=$false;Installed=$false;ExitCode=$null;Skipped=$true;Reason='PnPBatchRebootPending'}}
        if(Test-PnPInstallCheckpointCompleted -Path $Path){Write-Log "[$Label] ProgramData confirms this exact payload hash completed in an earlier PnP batch; suppressing duplicate launch." 'OK';return [pscustomobject]@{Launched=$false;Installed=$true;ExitCode=0;Skipped=$true;Reason='PnPCheckpointAlreadyInstalled'}}
        Set-PnPInstallCheckpointCurrent -Status 'Installing' -Label $Label -Path $Path -SourceArchivePath $SourceArchivePath -Version $Version
        if($script:PnPInstallCheckpointWriteFailure){return [pscustomobject]@{Launched=$false;Installed=$false;ExitCode=$null;Skipped=$true;Reason='PnPCheckpointWriteFailure'}}
    }
    if($script:UnattendedRestartViolation){
        Write-Log "[$Label] Installer launch blocked because an earlier package reported that it initiated a restart despite suppression." 'ERROR'
        return [pscustomobject]@{Launched=$false;Installed=$false;ExitCode=$null;Skipped=$true;Reason='RestartSuppressionViolation'}
    }
    if(-not (Test-Path -LiteralPath $Path -PathType Leaf)){
        Write-Log "[$Label] Offline installer file was not found at $Path; no installer was launched." 'ERROR'
        Register-PnPInstallFailure -Label $Label -Path $Path -Reason 'Installer file is missing'
        return [pscustomobject]@{Launched=$false;Installed=$false;ExitCode=$null;Skipped=$true;Reason='MissingFile'}
    }

    $argumentText=if($Arguments -is [array]){(@($Arguments|ForEach-Object{[string]$_}) -join ' ')}else{[string]$Arguments}
    $extension=[IO.Path]::GetExtension($Path).ToLowerInvariant()
    $launchPath=$Path
    $launchArgs=$argumentText
    $approved=$false
    $successCodes=@(0,3010)

    if($extension -eq '.msi'){
        $launchPath=Join-Path $env:SystemRoot 'System32\msiexec.exe'
        $launchArgs='/i "{0}" /qn /norestart REBOOT=ReallySuppress' -f $Path
        $approved=$true
        $Mode='MSI'
    }else{
        switch -Regex ($Mode) {
            '^InnoSetup$' {
                $approved=($argumentText -match '(?i)(?:^|\s)/VERYSILENT(?:\s|$)' -and $argumentText -match '(?i)(?:^|\s)/SUPPRESSMSGBOXES(?:\s|$)' -and $argumentText -match '(?i)(?:^|\s)/NORESTART(?:\s|$)')
                break
            }
            '^FreeCodecsMadVR$' {
                # Free-Codecs currently publishes madvr_Setup.exe with /S silent-install support.
                # A restart exit code remains subject to the shared restart-violation gate.
                $approved=($argumentText -match '(?i)(?:^|\s)/S(?:\s|$)')
                break
            }
            '^NvidiaDriver$' {
                $approved=($argumentText -match '(?i)(?:^|\s)-s(?:\s|$)' -and $argumentText -match '(?i)(?:^|\s)-n(?:\s|$)')
                $successCodes=@(0,1)
                break
            }
            '^IntelWireless$' {
                $approved=($argumentText -match '(?i)(?:^|\s)-s(?:\s|$)' -and $argumentText -match '(?i)(?:^|\s)-norestart(?:\s|$)')
                break
            }
            '^AmdRadeon$' {
                $approved=($argumentText -match '(?i)(?:^|\s)-INSTALL(?:\s|$)' -and $argumentText -notmatch '(?i)(?:^|\s)-boot(?:\s|$)')
                break
            }
            '^DellDup$' {
                $approved=($argumentText -match '(?i)(?:^|\s)/s(?:\s|$)' -and $argumentText -notmatch '(?i)(?:^|\s)/r(?:\s|$)')
                break
            }
            '^HpSoftpaq$' {
                $softpaqName=[IO.Path]::GetFileName($Path)
                $approved=($softpaqName -match '(?i)^sp\d+\.exe$' -and $argumentText -match '(?i)(?:^|\s)/s(?:\s|$)' -and $argumentText -notmatch '(?i)(?:^|\s)/(?:r|reboot)(?:\s|$)')
                break
            }
            default {
                $approved=($argumentText -match '(?i)(?:^|\s)/VERYSILENT(?:\s|$)' -and $argumentText -match '(?i)(?:^|\s)/SUPPRESSMSGBOXES(?:\s|$)' -and $argumentText -match '(?i)(?:^|\s)/NORESTART(?:\s|$)')
            }
        }
    }

    if(-not $approved){
        Write-Log "[$Label] Skipped unattended installation. This archived payload has no approved silent command line that suppresses restart; it remains available in the Desktop offline folder." 'WARN'
        Register-PnPInstallFailure -Label $Label -Path $Path -Reason 'No verified silent/no-restart command'
        return [pscustomobject]@{Launched=$false;Installed=$false;ExitCode=$null;Skipped=$true;Reason='NoVerifiedSilentNoRestartMode'}
    }
    if(-not $WorkingDirectory){$WorkingDirectory=Split-Path -Path $Path -Parent}

    try{
        Write-Log "[$Label] Starting the approved unattended installer mode '$Mode' with restart disabled." 'STEP'
        $process=Start-Process -FilePath $launchPath -ArgumentList $launchArgs -WorkingDirectory $WorkingDirectory -Wait -PassThru -WindowStyle Hidden -ErrorAction Stop
        $code=[int]$process.ExitCode
        if($code -eq 1641){
            $script:UnattendedRestartViolation=$true
            Register-PnPInstallFailure -Label $Label -Path $Path -Reason 'Installer reported restart initiated despite suppression policy' -ExitCode $code
            Write-Log "[$Label] CRITICAL: the installer returned 1641, meaning a restart was initiated despite the no-restart policy. No later installer will be launched." 'ERROR'
            return [pscustomobject]@{Launched=$true;Installed=$false;ExitCode=$code;RestartViolation=$true;Process=$process}
        }
        if($code -eq 3010 -or ($Mode -eq 'NvidiaDriver' -and $code -eq 1) -or ($Mode -eq 'AmdRadeon' -and $code -eq 3)){$script:UnattendedRebootPending=$true}
        if($Mode -eq 'AmdRadeon' -and $code -eq 3){$successCodes+=3}
        $installed=($code -in $successCodes)
        if($installed -and $script:UPnPDevicesInstall){
            $checkpointResult=Register-PnPInstallCompletion -Label $Label -Path $Path -SourceArchivePath $SourceArchivePath -Version $Version -ExitCode $code
            if($checkpointResult.BatchRebootRequired){[void](Invoke-PnPBatchRestart)}
        }
        elseif(-not $installed -and $script:UPnPDevicesInstall){Register-PnPInstallFailure -Label $Label -Path $Path -Reason 'Installer returned a failure code' -ExitCode $code}
        Write-Log "[$Label] Unattended installer exit code $code; restart was not requested." $(if($installed){'OK'}else{'WARN'})
        return [pscustomobject]@{Launched=$true;Installed=$installed;ExitCode=$code;Process=$process;RestartViolation=$false}
    }catch{
        Register-PnPInstallFailure -Label $Label -Path $Path -Reason $_.Exception.Message
        Write-Log "[$Label] Unattended installation failed: $($_.Exception.Message). The installer remains in the offline folder." 'WARN'
        return [pscustomobject]@{Launched=$true;Installed=$false;ExitCode=$null;Error=$_.Exception.Message}
    }
}

function Get-InstallerFromPackage {
    param([Parameter(Mandatory)][string]$PackagePath,[Parameter(Mandatory)][string]$ExtractDirectory)
    $ext=[IO.Path]::GetExtension($PackagePath).ToLowerInvariant()
    if($ext -eq '.msi'){return [pscustomobject]@{Path=$PackagePath;Arguments=@();Kind='MSI'}}
    if($ext -eq '.exe'){$null=Write-Log "The downloaded EXE is preserved; no package-specific quiet/no-restart command is known for '$PackagePath'." 'INFO';return $null}
    try{Expand-Archive -LiteralPath $PackagePath -DestinationPath $ExtractDirectory -Force -ErrorAction Stop}catch{return $null}
    $msi=Get-ChildItem -LiteralPath $ExtractDirectory -Recurse -File -ErrorAction SilentlyContinue|Where-Object{$_.Extension -ieq '.msi'}|Sort-Object FullName|Select-Object -First 1
    if($msi){return [pscustomobject]@{Path=$msi.FullName;Arguments=@();Kind='MSI'}}
    $exe=Get-ChildItem -LiteralPath $ExtractDirectory -Recurse -File -ErrorAction SilentlyContinue|Where-Object{$_.Extension -ieq '.exe' -and $_.Name -match '(?i)setup|install|installer'}|Sort-Object FullName|Select-Object -First 1
    if($exe){Write-Log "The extracted EXE '$($exe.Name)' is preserved; no package-specific quiet/no-restart command is known." 'INFO'}
    return $null
}

function Test-PnPForceReplayAllowed {
    param(
        [Parameter(Mandatory)]$Package,
        [Parameter(Mandatory)]$GateResult,
        [Parameter(Mandatory)]$InstalledDrivers,
        [Parameter(Mandatory)]$InstalledSoftware
    )
    if(-not $script:ForceOfflineInstall -or -not [bool]$GateResult.Satisfied -or -not [string]$GateResult.Device){return $false}
    $wanted=Convert-ToComparableVersion ([string]$Package.Version)
    $releaseDate=$null
    try{if([string]$Package.ReleaseDate){$releaseDate=[datetime]$Package.ReleaseDate}}catch{}
    if(Test-PackageLooksLikeDriver -Package $Package){
        $matchingDriverRecords=@($InstalledDrivers|Where-Object{[string]$_.DeviceName -eq [string]$GateResult.Device})
        foreach($driver in $matchingDriverRecords){
            $have=Convert-ToComparableVersion ([string]$driver.DriverVersion)
            $haveDate=$null
            try{if([string]$driver.DriverDate){$haveDate=[datetime]$driver.DriverDate}}catch{}
            if($wanted -and $have -and $have -gt $wanted){return $false}
            if($wanted -and $have -and $have -eq $wanted){
                if($releaseDate -and $haveDate -and $haveDate -gt $releaseDate){return $false}
                return $true
            }
            if($releaseDate -and $haveDate -and $haveDate -eq $releaseDate){return $true}
        }
        return $false
    }
    $softwareMatches=@($InstalledSoftware|Where-Object{[string]$_.DisplayName -eq [string]$GateResult.Device})
    foreach($software in $softwareMatches){
        $have=Convert-ToComparableVersion ([string]$software.DisplayVersion)
        if($wanted -and $have -and $have -eq $wanted){return $true}
    }
    return $false
}

function Get-PackageKey {
    param([Parameter(Mandatory)]$Package)
    $raw = "{0}|{1}|{2}|{3}" -f [string]$Package.Category,[string]$Package.Title,[string]$Package.Version,[string]$Package.DownloadUrl
    $sha = [Security.Cryptography.SHA256]::Create()
    try { return ([BitConverter]::ToString($sha.ComputeHash([Text.Encoding]::UTF8.GetBytes($raw))).Replace('-','')).ToLowerInvariant() }
    finally { $sha.Dispose() }
}


function Get-PackageInstallFingerprint {
    param(
        [Parameter(Mandatory)]$Package,
        [Parameter(Mandatory)]$Devices
    )
    $isDriver=[bool](Test-PackageLooksLikeDriver -Package $Package)
    $family=if($isDriver){Get-PackageComponentFamily -Package $Package}else{'Software'}
    $title=(([string]$Package.Title) -replace '\s+',' ').Trim().ToLowerInvariant()
    $version=(([string]$Package.Version) -replace '\s+','').Trim().ToLowerInvariant()
    $arch=([string]$Package.TargetArchitecture).ToLowerInvariant()
    $targets=New-Object System.Collections.Generic.List[string]
    if($isDriver){
        foreach($id in @(Get-PackageHardwareIds -Package $Package)){
            if($id){[void]$targets.Add(([string]$id).ToUpperInvariant())}
        }
        if($targets.Count -eq 0 -and $family){
            foreach($d in @($Devices)){
                $df=Get-DeviceComponentFamily -Device $d
                if($df -and $df -eq $family){
                    $did=[string]$d.PNPDeviceID
                    if($did){[void]$targets.Add($did.ToUpperInvariant())}
                }
            }
        }
    }
    if($targets.Count -eq 0){[void]$targets.Add('UNRESOLVED')}
    $targetText=(@($targets|Sort-Object -Unique)-join ';')
    $raw="$family|$title|$version|$arch|$targetText"
    $sha=[Security.Cryptography.SHA256]::Create()
    try{return ([BitConverter]::ToString($sha.ComputeHash([Text.Encoding]::UTF8.GetBytes($raw))).Replace('-','')).ToLowerInvariant()}
    finally{$sha.Dispose()}
}

function Expand-LegacyLedgerNode {
    param([AllowNull()]$Node)
    $out=New-Object System.Collections.Generic.List[object]
    if($null -eq $Node){ return @() }
    if($Node -is [System.Array] -or $Node -is [System.Collections.IList]){
        foreach($child in $Node){ foreach($entry in @(Expand-LegacyLedgerNode -Node $child)){[void]$out.Add($entry)} }
    } elseif($Node -is [System.Management.Automation.PSCustomObject] -or $Node -is [hashtable]){
        $fp=''
        try{$fp=[string]$Node.Fingerprint}catch{}
        if($fp -match '^[A-Fa-f0-9]{64}$'){
            [void]$out.Add([pscustomobject]@{Fingerprint=$fp.ToLowerInvariant();Title=[string]$Node.Title;Version=[string]$Node.Version;Category=[string]$Node.Category;TargetArchitecture=[string]$Node.TargetArchitecture;InstalledAt=[string]$Node.InstalledAt;ExitCode=if($null -ne $Node.ExitCode){[int]$Node.ExitCode}else{0}})
        }
        # Older v88 writers accidentally serialized arrays inside { value: [...] }.
        try{if($null -ne $Node.value){foreach($entry in @(Expand-LegacyLedgerNode -Node $Node.value)){[void]$out.Add($entry)}}}catch{}
        try{if($null -ne $Node.Rows){foreach($entry in @(Expand-LegacyLedgerNode -Node $Node.Rows)){[void]$out.Add($entry)}}}catch{}
        try{if($null -ne $Node.Ledger){foreach($entry in @(Expand-LegacyLedgerNode -Node $Node.Ledger)){[void]$out.Add($entry)}}}catch{}
    }
    return @($out.ToArray())
}

function Read-PackageInstallLedger {
    $path=Join-Path $DownloadRoot 'ASUS-Package-Install-Ledger.json'
    if(-not(Test-Path $path)){return @()}
    try{
        $root=Get-Content -LiteralPath $path -Raw -ErrorAction Stop|ConvertFrom-Json
        $flat=@(Expand-LegacyLedgerNode -Node $root)
        $dedup=@{}
        foreach($entry in $flat){
            $fp=([string]$entry.Fingerprint).ToLowerInvariant()
            if($fp -and (-not $dedup.ContainsKey($fp))){$dedup[$fp]=$entry}
            elseif($fp -and [string]$entry.InstalledAt -gt [string]$dedup[$fp].InstalledAt){$dedup[$fp]=$entry}
        }
        $rows=@($dedup.Values | Sort-Object Fingerprint)
        Write-Log "Loaded and normalized $($rows.Count) unique successful package fingerprint(s) from the persistent ledger." 'INFO'
        return $rows
    }catch{
        Write-Log "Package install ledger could not be read; current live-state checks will still govern installation. $($_.Exception.Message)" 'WARN'
        return @()
    }
}

function Save-PackageInstallLedger {
    param([Parameter(Mandatory)]$Rows)
    $path=Join-Path $DownloadRoot 'ASUS-Package-Install-Ledger.json'
    try{
        $dedup=@{}
        foreach($entry in @($Rows)){
            if($null -eq $entry){continue}
            $fp=([string]$entry.Fingerprint).ToLowerInvariant()
            if($fp -match '^[a-f0-9]{64}$'){$dedup[$fp]=$entry}
        }
        $clean=@($dedup.Values | Sort-Object Fingerprint)
        $tmp=$path+'.tmp'
        ConvertTo-Json -InputObject $clean -Depth 8 | Set-Content -LiteralPath $tmp -Encoding UTF8
        Move-Item -LiteralPath $tmp -Destination $path -Force
    }catch{Write-Log "Could not save package install ledger: $($_.Exception.Message)" 'WARN'}
}

function Add-PackageInstallLedgerEntry {
    param([Parameter(Mandatory)]$Ledger,[Parameter(Mandatory)]$Package,[Parameter(Mandatory)][string]$Fingerprint,[int]$ExitCode=0)
    $existing=@($Ledger|Where-Object{$_.Fingerprint -ne $Fingerprint})
    $existing += [pscustomobject]@{Fingerprint=$Fingerprint.ToLowerInvariant();Title=[string]$Package.Title;Version=[string]$Package.Version;Category=[string]$Package.Category;TargetArchitecture=[string]$Package.TargetArchitecture;InstalledAt=(Get-Date).ToString('o');ExitCode=$ExitCode;LocalPath=[string]$Package.LocalPath}
    return @($existing)
}

function Get-SafePackageName {
    param([Parameter(Mandatory)]$Package)
    $safe=("$($Package.Category)-$($Package.Title)" -replace '[^\w\.-]+','_').Trim('_')
    if(-not$safe){$safe='ASUS-Package'}
    return $safe
}

function Get-PackageDestination {
    param([Parameter(Mandatory=$true)]$Package,[Parameter(Mandatory=$true)][string]$AsusDirectory)

    $safe=Get-SafePackageName -Package $Package
    $version=[string]$Package.Version
    $version=($version -replace '[^A-Za-z0-9\.-]+','_').Trim('_')
    if(-not $version){$version='noversion'}

    $hashTag=''
    if(([string]$Package.SHA256) -match '^[A-Fa-f0-9]{64}$'){
        $hashTag=([string]$Package.SHA256).Substring(0,12).ToUpperInvariant()
    } else {
        $hashTag='NOHASH'
    }

    $uriName='package.bin'
    try{$uriName=[IO.Path]::GetFileName(([uri]$Package.DownloadUrl).AbsolutePath)}catch{}
    if(-not $uriName -or $uriName -notmatch '\.[A-Za-z0-9]{2,8}$'){$uriName='package.bin'}

    # Include version + SHA prefix in the archive filename. This prevents an old
    # package revision from occupying the same path as a newer catalog revision.
    return (Join-Path $AsusDirectory ("{0}-v{1}-{2}-{3}" -f $safe,$version,$hashTag,$uriName))
}

function Read-PackageResumeState {
    $path=Join-Path $DownloadRoot 'ASUS-Package-Resume-State.json'
    $legacyPaths=@((Join-Path $env:ProgramData 'ROG-G635LW-Installer-v23\ASUS-Package-Resume-State.json'),(Join-Path $env:ProgramData 'ROG-G635LW-Installer-v23\State\ASUS-Package-Resume-State.json'))
    $source=$null
    if(Test-Path $path){$source=$path}else{foreach($legacyPath in $legacyPaths){if(Test-Path $legacyPath){$source=$legacyPath;break}}}
    if(-not $source){return @()}
    try{
        $raw=Get-Content -LiteralPath $source -Raw -ErrorAction Stop|ConvertFrom-Json
        $flat=New-Object System.Collections.Generic.List[object]
        foreach($item in @($raw)){
            if($null -eq $item){continue}
            if($item -is [System.Management.Automation.PSCustomObject] -and $item.PSObject.Properties['value']){foreach($nested in @($item.value)){if($nested -and $nested.PSObject.Properties['PackageKey']){[void]$flat.Add((Normalize-PackageResumeRow -Row $nested))}}}
            elseif($item.PSObject.Properties['PackageKey']){[void]$flat.Add((Normalize-PackageResumeRow -Row $item))}
        }
        $byKey=@{}
        foreach($r in $flat){$k=[string]$r.PackageKey;if(-not $k){continue};$rank=0;if([string]$r.InstallStatus -match '^Installed'){$rank=3}elseif([string]$r.InstallStatus -match '^Installing$'){$rank=2}elseif([string]$r.DownloadStatus -eq 'Downloaded'){$rank=1};if(-not $byKey.ContainsKey($k) -or $rank -ge $byKey[$k].Rank){$byKey[$k]=@{Rank=$rank;Row=$r}}}
        $rows=@($byKey.Values|ForEach-Object{$_.Row})
        if($source -ne $path -and $rows.Count -gt 0){Write-Log "Resume migration: imported $($rows.Count) normalized package row(s) from $source" 'OK'}
        Write-Log "Resume state normalized to $($rows.Count) unique package checkpoint row(s)." 'INFO'
        return $rows
    }catch{Write-Log "ASUS package resume state was unreadable; preserving file and reconstructing from live package checks. $($_.Exception.Message)" 'WARN';return @()}
}

function Normalize-PackageResumeRow {
    param([Parameter(Mandatory)]$Row)
    # Resume JSON created by older versions can lack properties introduced later.
    # PSCustomObject does not permit assignment to a property that does not exist,
    # which was the direct cause of the v20/v21 resume-state failure.
    $defaults=@{
        PackageKey=''; Title=''; Version=''; DownloadUrl=''; LocalPath='';
        DownloadStatus='Pending'; InstallStatus='Pending'; LastAction=''; Updated=''
    }
    foreach($name in $defaults.Keys){
        $prop=$Row.PSObject.Properties[$name]
        if($null -eq $prop){
            $Row | Add-Member -MemberType NoteProperty -Name $name -Value $defaults[$name] -Force
        }
    }
    return $Row
}

function Save-PackageResumeState {
    param([Parameter(Mandatory)]$Rows)
    $path=Join-Path $DownloadRoot 'ASUS-Package-Resume-State.json'
    try{$tmp=$path+'.tmp';ConvertTo-Json -InputObject @($Rows) -Depth 8|Set-Content -LiteralPath $tmp -Encoding UTF8;Move-Item -LiteralPath $tmp -Destination $path -Force}catch{Write-Log "Could not save ASUS package resume state: $($_.Exception.Message)" 'WARN'}
}

function Find-ExistingAsusPackage {
    param([Parameter(Mandatory=$true)]$Package,[Parameter(Mandatory=$true)][string]$AsusDirectory,[Parameter(Mandatory=$true)][string]$PreferredPath)

    $oneTimeText="$($Package.Category) $($Package.Title) $($Package.Description) $($Package.DownloadUrl)"
    $oneTimeRecord=Get-OneTimeAppCacheRecord -Text $oneTimeText
    if($oneTimeRecord -and [bool]$oneTimeRecord.Installed -and -not $script:OverwriteExisting){
        if($script:UPnPDevicesInstall){
            $cachedVersion=Convert-ToComparableVersion ([string]$oneTimeRecord.Version)
            $candidateVersion=Convert-ToComparableVersion ([string]$Package.Version)
            if($cachedVersion -and $candidateVersion -and $candidateVersion -gt $cachedVersion){Write-Log "[$($Package.Title)] Newer catalog version $($Package.Version) supersedes the older installed AppCache record $($oneTimeRecord.Version); preserving the old archive and checking the live installed version." 'INFO';return $PreferredPath}
        }
        return $PreferredPath
    }
    if($oneTimeRecord -and [bool]$oneTimeRecord.Downloaded){
        if(Test-OneTimeAppCacheArtifact -Record $oneTimeRecord){
            if([string]$oneTimeRecord.Version){
                $cachedVersion=Convert-ToComparableVersion ([string]$oneTimeRecord.Version)
                $candidateVersion=Convert-ToComparableVersion ([string]$Package.Version)
                if(-not ($script:UPnPDevicesInstall -and $cachedVersion -and $candidateVersion -and $candidateVersion -gt $cachedVersion)){$Package.Version=[string]$oneTimeRecord.Version}
                else{Write-Log "[$($Package.Title)] Retaining newer catalog version $($Package.Version); the older AppCache package stays untouched." 'INFO';return $PreferredPath}
            }
            if([string]$oneTimeRecord.SourceUri){$Package.DownloadUrl=[string]$oneTimeRecord.SourceUri}
            $Package.SHA256=[string]$oneTimeRecord.PublishedSHA256
            Write-Log "[$($Package.Title)] AppCache pins the previously downloaded payload '$($oneTimeRecord.FilePath)' (version=$($oneTimeRecord.Version)); the package path and first-file contents are preserved." 'INFO'
            return [string]$oneTimeRecord.FilePath
        }
        $script:OneTimeAppCacheBlockingFailure=$true
        Write-Log "[$($Package.Title)] AppCache has a download flag but the original file failed verification. Refusing to select another version or overwrite the original archive." 'ERROR'
        return $PreferredPath
    }

    # First choice is always the new version/hash-aware preferred path.
    if(Test-Path $PreferredPath){return $PreferredPath}

    $safe=Get-SafePackageName -Package $Package
    $expected=''
    if(([string]$Package.SHA256) -match '^[A-Fa-f0-9]{64}$'){
        $expected=([string]$Package.SHA256).ToUpperInvariant()
    }

    $uriName=''
    try{$uriName=[IO.Path]::GetFileName(([uri]$Package.DownloadUrl).AbsolutePath)}catch{}

    $matches=@()
    if($uriName){
        $matches=@(Get-ChildItem -LiteralPath $AsusDirectory -Recurse -File -ErrorAction SilentlyContinue |
            Where-Object{$_.Name -like "*$safe*$uriName" -and $_.Length -gt 0})
    }
    if($matches.Count -eq 0){
        $matches=@(Get-ChildItem -LiteralPath $AsusDirectory -Recurse -File -ErrorAction SilentlyContinue |
            Where-Object{$_.Name -like "*$safe*" -and $_.Length -gt 0})
    }

    # IMPORTANT: never reuse an archive file solely because its title matches.
    # Reuse it only if its actual SHA matches the current ASUS catalog hash.
    if($expected){
        foreach($m in @($matches)){
            try{
                $actual=(Get-FileHash -LiteralPath $m.FullName -Algorithm SHA256).Hash.ToUpperInvariant()
                if($actual -eq $expected){
                    Write-Log "Existing archive match found by SHA-256: $($m.FullName)" 'OK'
                    return $m.FullName
                }
            }catch{}
        }
        if($matches.Count -gt 0){
            Write-Log ("Current ASUS package has a different SHA-256 from {0} existing archive candidate(s); stale files are retained and a new version/hash-specific file will be downloaded." -f $matches.Count) 'INFO'
        }
    } elseif($matches.Count -gt 0) {
        return (@($matches|Sort-Object LastWriteTime -Descending|Select-Object -First 1).FullName)
    }

    return $null
}

function Get-LegacyInstalledAsusTitles {
    # v10 did not persist a per-package checkpoint before an installer was launched. To avoid
    # reinstalling packages that v10 already completed, import its final manifest/log evidence
    # when available. This is only a migration aid; v13's own JSON checkpoint is authoritative.
    $titles=New-Object System.Collections.Generic.List[string]
    $legacyBase=Join-Path $env:ProgramData 'ROG-G635LW-Installer-v10'
    $csv=Join-Path $DownloadRoot 'Download-Manifest.csv'
    $csvCandidates=@($csv, (Join-Path $legacyBase 'Download-Manifest.csv'))
    foreach($c in $csvCandidates){
        if(Test-Path $c){
            try{
                foreach($r in @(Import-Csv -LiteralPath $c)){
                    if([string]$r.InstallStatus -match '^Installed\((0|3010|1641)\)$' -and $r.Title){$titles.Add([string]$r.Title)}
                }
            }catch{}
        }
    }
    $logDir=Join-Path $legacyBase 'Logs'
    if(Test-Path $logDir){
        foreach($lf in @(Get-ChildItem -LiteralPath $logDir -Filter 'Installer-*.log' -File -ErrorAction SilentlyContinue)){
            try{
                foreach($line in Get-Content -LiteralPath $lf.FullName -ErrorAction SilentlyContinue){
                    if($line -match 'Full ASUS setup completed for (.+?) \(exit (0|3010|1641)\)\.'){$titles.Add($matches[1])}
                }
            }catch{}
        }
    }
    return @($titles|Sort-Object -Unique)
}


function Get-BootMarker {
    try { return (Get-CimInstance Win32_OperatingSystem -ErrorAction Stop).LastBootUpTime.ToUniversalTime().ToString('o') }
    catch { return (Get-Date).ToUniversalTime().Date.ToString('o') }
}

function Test-PendingSystemReboot {
    $pending=$false
    try { if(Test-Path 'HKLM:\SOFTWARE\Microsoft\Windows\CurrentVersion\Component Based Servicing\RebootPending'){$pending=$true} } catch {}
    try { if(Test-Path 'HKLM:\SOFTWARE\Microsoft\Windows\CurrentVersion\WindowsUpdate\Auto Update\RebootRequired'){$pending=$true} } catch {}
    try {
        $v=Get-ItemProperty -Path 'HKLM:\SYSTEM\CurrentControlSet\Control\Session Manager' -Name PendingFileRenameOperations -ErrorAction SilentlyContinue
        if($v.PendingFileRenameOperations){$pending=$true}
    } catch {}
    return $pending
}


function Invoke-PnpDeviceRescan {
    # IMPORTANT: there is intentionally NO timeout. Windows PnP is allowed to complete
    # the entire hardware rescan, even if it takes several minutes. This is a local
    # device-enumeration operation; it does not download drivers or software.
    Write-Log 'PnP rescan is a LOCAL Windows hardware/device enumeration step; it does NOT download drivers, software, updates, or .exe files.' 'STEP'
    Write-Log 'Starting pnputil /scan-devices with NO timeout. The scan will be allowed to run until Windows reports that the PnP operation has completed.' 'INFO'
    try {
        $pnputil=Join-Path $env:SystemRoot 'System32\pnputil.exe'
        if(-not(Test-Path $pnputil)){Write-Log 'PnPUtil was not found; continuing with WMI/CIM device enumeration.' 'WARN';return}
        $p=New-Object System.Diagnostics.Process
        $p.StartInfo=New-Object System.Diagnostics.ProcessStartInfo
        $p.StartInfo.FileName=$pnputil
        $p.StartInfo.Arguments='/scan-devices'
        $p.StartInfo.UseShellExecute=$false
        $p.StartInfo.CreateNoWindow=$true
        # Do not redirect stdout/stderr here. The scan is allowed to run indefinitely and
        # redirecting a child process can theoretically block if its pipe buffer fills.
        $p.StartInfo.RedirectStandardOutput=$false
        $p.StartInfo.RedirectStandardError=$false
        $null=$p.Start()
        $lastReport=0
        while(-not $p.HasExited){
            Start-Sleep -Seconds 1
            if($p.HasExited){break}
            $elapsed=[int]((Get-Date)-$p.StartTime).TotalSeconds
            if($elapsed -ge ($lastReport+10)){
                Write-Log "PnP rescan still running locally... ${elapsed}s elapsed; no network download is occurring in this step. Waiting for Windows PnP to finish the complete device scan." 'INFO'
                $lastReport=$elapsed
            }
        }
        $p.WaitForExit()
        if($p.ExitCode -eq 0){Write-Log 'PnPUtil device rescan completed successfully. All Windows-reported PnP scan work has completed.' 'OK'}else{Write-Log "PnPUtil device rescan returned exit code $($p.ExitCode); the process itself has completed, so continuing with the live inventory." 'WARN'}
        Start-Sleep -Seconds 2
    } catch { Write-Log "PnPUtil device rescan failed: $($_.Exception.Message). Continuing with the live inventory." 'WARN' }
}

function Get-InstalledDriverInventory {
    Write-Log 'Building full installed signed-driver inventory for resume reconciliation.' 'STEP'
    $rows=New-Object System.Collections.Generic.List[object]
    $presentIds=@{}

    # Win32_PnPSignedDriver does NOT expose a documented 'Present' property. v13
    # incorrectly filtered on $_.Present, which caused every installed driver to be
    # discarded and produced the observed "0 present device-driver records" result.
    # Build the live device list separately and reconcile by PNPDeviceID instead.
    try {
        foreach($d in @(Get-CimInstance Win32_PnPEntity -ErrorAction Stop | Where-Object {$_.PNPDeviceID})) {
            $presentIds[[string]$d.PNPDeviceID]=$true
        }
        Write-Log "Live PnP device inventory contains $($presentIds.Count) device instance IDs." 'OK'
    } catch {
        Write-Log "Live PnP device inventory could not be read: $($_.Exception.Message)" 'WARN'
    }

    $allDrivers=@()
    try {
        $allDrivers=@(Get-CimInstance Win32_PnPSignedDriver -ErrorAction Stop | Where-Object {$_.DeviceID})
    } catch {
        Write-Log "Win32_PnPSignedDriver inventory query failed: $($_.Exception.Message)" 'WARN'
    }

    foreach($d in $allDrivers) {
        $id=[string]$d.DeviceID
        # Prefer currently present devices. If the PnP entity query itself failed or
        # returned no IDs, retain the signed-driver records rather than falsely reporting zero.
        if($presentIds.Count -gt 0 -and -not $presentIds.ContainsKey($id)){continue}
        $rows.Add([pscustomobject]@{
            DeviceName=[string]$d.DeviceName
            Manufacturer=[string]$d.Manufacturer
            DeviceID=$id
            HardwareID=if($d.PSObject.Properties['HardwareID']){(@($d.HardwareID) -join ';')}else{''}
            DeviceClass=if($d.PSObject.Properties['DeviceClass']){[string]$d.DeviceClass}else{''}
            DriverVersion=[string]$d.DriverVersion
            DriverDate=[string]$d.DriverDate
            InfName=[string]$d.InfName
            DriverProvider=[string]$d.DriverProviderName
            IsSigned=[bool]$d.IsSigned
            Started=[bool]$d.Started
            Status=[string]$d.Status
        })
    }

    # Safety fallback: if the live-device join unexpectedly produced no records,
    # retain the raw signed-driver inventory so resume reconciliation cannot jump
    # ahead merely because a WMI provider returned an unusual device list.
    if($rows.Count -eq 0 -and $allDrivers.Count -gt 0) {
        Write-Log 'Live PnP/signed-driver join returned zero records; using the raw Win32_PnPSignedDriver records as a safe fallback.' 'WARN'
        foreach($d in $allDrivers) {
            $rows.Add([pscustomobject]@{
                DeviceName=[string]$d.DeviceName
                Manufacturer=[string]$d.Manufacturer
                DeviceID=[string]$d.DeviceID
                HardwareID=if($d.PSObject.Properties['HardwareID']){(@($d.HardwareID) -join ';')}else{''}
                DeviceClass=if($d.PSObject.Properties['DeviceClass']){[string]$d.DeviceClass}else{''}
                DriverVersion=[string]$d.DriverVersion
                DriverDate=[string]$d.DriverDate
                InfName=[string]$d.InfName
                DriverProvider=[string]$d.DriverProviderName
                IsSigned=[bool]$d.IsSigned
                Started=[bool]$d.Started
                Status=[string]$d.Status
            })
        }
    }

    Write-Log "Installed signed-driver inventory contains $($rows.Count) device-driver records after live-device reconciliation." 'OK'
    return $rows.ToArray()
}
function Get-InstalledSoftwareInventory {
    $rows=New-Object System.Collections.Generic.List[object]
    $roots=@(
        'HKLM:\SOFTWARE\Microsoft\Windows\CurrentVersion\Uninstall\*',
        'HKLM:\SOFTWARE\WOW6432Node\Microsoft\Windows\CurrentVersion\Uninstall\*',
        'HKCU:\SOFTWARE\Microsoft\Windows\CurrentVersion\Uninstall\*'
    )
    foreach($root in $roots){
        try{
            foreach($x in @(Get-ItemProperty $root -ErrorAction SilentlyContinue | Where-Object {$_.DisplayName})){
                $rows.Add([pscustomobject]@{
                    DisplayName=[string]$x.DisplayName
                    DisplayVersion=[string]$x.DisplayVersion
                    Publisher=[string]$x.Publisher
                    InstallLocation=[string]$x.InstallLocation
                })
            }
        }catch{}
    }
    return $rows.ToArray()
}

function Convert-ToComparableVersion {
    param([string]$Value)
    if(-not $Value){return $null}
    $v=($Value -replace '^[Vv]\s*','').Trim()
    $m=[regex]::Match($v,'\d+(?:\.\d+){0,3}')
    if(-not $m.Success){return $null}
    try{return [version]$m.Value}catch{return $null}
}


function Get-PackageHardwareIds {
    param([Parameter(Mandatory)]$Package)
    $ids=New-Object System.Collections.Generic.List[string]
    $text=''
    try { $text = "$($Package.Title) $($Package.Category) $($Package.DownloadUrl) $($Package.Raw | ConvertTo-Json -Depth 40 -Compress)" } catch { $text = "$($Package.Title) $($Package.Category) $($Package.DownloadUrl)" }
    # Hardware IDs are opaque strings; use them only for exact/case-insensitive comparisons.
    # Capture PCI, USB, HDAUDIO and ACPI-style identifiers exposed by ASUS metadata.
    foreach($m in [regex]::Matches($text,'(?i)(?:PCI\\)?VEN_[0-9A-F]{4}&DEV_[0-9A-F]{4}(?:&SUBSYS_[0-9A-F]{8})?')){[void]$ids.Add($m.Value)}
    foreach($m in [regex]::Matches($text,'(?i)USB\\VID_[0-9A-F]{4}&PID_[0-9A-F]{4}(?:\\[^"''\s,}]+)?')){[void]$ids.Add($m.Value)}
    foreach($m in [regex]::Matches($text,'(?i)HDAUDIO\\FUNC_[0-9A-F]{2}&VEN_[0-9A-F]{4}&DEV_[0-9A-F]{4}(?:[^"''\s,}]*)')){[void]$ids.Add($m.Value)}
    foreach($m in [regex]::Matches($text,'(?i)ACPI\\[A-Z0-9_]+(?:&[A-Z0-9_]+)*')){[void]$ids.Add($m.Value)}
    return @($ids | Sort-Object -Unique)
}

function Get-DeviceHardwareIds {
    param([Parameter(Mandatory)]$Device)
    $ids=New-Object System.Collections.Generic.List[string]
    $instance=''
    foreach($prop in @('PNPDeviceID','DeviceID','InstanceId','HardwareID','HardwareIds','CompatibleIds')){
        try {
            $v=$Device.PSObject.Properties[$prop]
            if($v -and $v.Value){
                if($prop -in @('PNPDeviceID','DeviceID','InstanceId')){$instance=[string]$v.Value}
                foreach($id in @($v.Value)){if(-not [string]::IsNullOrWhiteSpace([string]$id)){[void]$ids.Add(([string]$id).Trim())}}
            }
        } catch {}
    }
    if(-not $instance){try{$instance=[string]$Device.PNPDeviceID}catch{}}
    if($instance -and (Get-Command Get-PnpDeviceProperty -ErrorAction SilentlyContinue)){
        foreach($key in @('DEVPKEY_Device_HardwareIds','DEVPKEY_Device_CompatibleIds')){
            try{$r=Get-PnpDeviceProperty -InstanceId $instance -KeyName $key -ErrorAction Stop;foreach($id in @($r.Data)){if(-not [string]::IsNullOrWhiteSpace([string]$id)){[void]$ids.Add(([string]$id).Trim())}}}catch{}
        }
    }
    return @($ids | Where-Object {$_} | Sort-Object -Unique)
}

function Get-PackageComponentFamily {
    param([Parameter(Mandatory)]$Package)
    $t="$($Package.Category) $($Package.Title)"
    switch -Regex ($t) {
        'Realtek.*LAN|LAN Driver|RTL8111H|RTL8125D' { return 'Realtek LAN' }
        'Intel.*Rapid Storage|\bIRST\b|Rapid Storage|\bRST\b|VMD|Volume Management' { return 'Intel Rapid Storage/VMD' }
        'AMD.*(Radeon|Graphics|Display|VGA)|ATI.*(Radeon|Graphics|Display|VGA)|Radeon|\bVEN_1002\b' { return 'AMD Graphics' }
        'Intel.*Graphic|Intel.*Display' { return 'Intel Graphics' }
        'Innovation Platform Framework|\bIPF\b' { return 'Intel Innovation Platform Framework' }
        'Platform.*Monitoring|\bPMT\b' { return 'Intel Platform Monitoring' }
        'Platform Power Management|\bPPM\b' { return 'Intel Platform Power' }
        'Serial IO' { return 'Intel Serial IO' }
        'Dynamic Tuning|\bDTT\b' { return 'Intel Dynamic Tuning' }
        'Execution Technology|Trusted Execution Technology|\bTXT\b' { return 'Intel Trusted Execution Technology' }
        'Converged Security|Management Engine|\bCSME\b|\bMEI\b' { return 'Intel Management Engine' }
        'VPU|Vision Processing' { return 'Intel VPU' }
        'Gaussian|\bGNA\b' { return 'Intel GNA' }
        'NumberPad|NumPad|Numpad|Numeric Keypad' { return 'ASUS NumberPad' }
        'Smart Sound|\bSST\b' { return 'Intel Smart Sound' }
        'Bluetooth' { return 'Bluetooth' }
        'Wireless|WLAN|Wi-?Fi' { return 'Wireless LAN' }
        'NVIDIA.*Graphic|NVIDIA.*Display|GeForce' { return 'NVIDIA Graphics' }
        'Audio|Sound|Realtek.*Audio' { return 'Audio' }
        'Touchpad|Precision TouchPad' { return 'Touchpad' }
        'Camera|Webcam|IR' { return 'Camera/IR' }
        'Card Reader' { return 'Card Reader' }
        'Thunderbolt' { return 'Thunderbolt' }
        'USB' { return 'USB' }
        'Chipset' { return 'Chipset' }
        default { return '' }
    }
}

function Test-DriverPackageHardwareAssociation {
    param(
        [Parameter(Mandatory)]$Package,
        [Parameter(Mandatory)]$Devices,
        [Parameter(Mandatory)]$InstalledDrivers
    )
    if(-not (Test-PackageLooksLikeDriver -Package $Package)){ return [pscustomobject]@{Applicable=$true;Reason='Non-driver package; hardware-ID gate not required';Family=''} }
    $family=Get-PackageComponentFamily -Package $Package
    $pkgIds=@(Get-PackageHardwareIds -Package $Package)
    $allDevices=@($Devices)
    $allInstalled=@($InstalledDrivers)

    # v45 CRITICAL SPECIAL-CASE: Realtek LAN and Intel IRST/VMD are not allowed to
    # disappear behind incomplete ASUS catalog metadata. ASUS publishes separate
    # Realtek variants and an Intel IRST package for G635LW. Evaluate these families
    # against the live controller BEFORE generic catalog hardware-ID metadata.
    $pkgText="$($Package.Title) $($Package.Category)"
    # v62 CRITICAL: Intel Innovation Platform Framework is a first-class ASUS package.
    # G635LW Arrow Lake-HX systems expose IPF through System Devices/ACPI/PCI entries,
    # and ASUS package metadata can omit those hardware IDs. Match the live IPF devices
    # explicitly so the official ASUS IPF package cannot be archived and then skipped.
    if($family -eq 'Intel Innovation Platform Framework'){
        $ipfDevices=@($allDevices | Where-Object {
            $blob="$($_.Name) $($_.Manufacturer) $($_.PNPDeviceID) $($_.HardwareID)"
            $blob -match '(?i)Innovation Platform Framework|ACPI\\INTC(10[0-9A-F]{2}|35[0-9A-F]{2})|PCI\\VEN_8086&DEV_(AD03|7F23)'
        })
        if($ipfDevices.Count -gt 0 -and $pkgText -match '(?i)Innovation Platform Framework|\bIPF\b'){
            return [pscustomobject]@{Applicable=$true;Reason='CRITICAL Intel IPF package explicitly matched live Innovation Platform Framework ACPI/PCI device(s)';Family=$family}
        }
        if($ipfDevices.Count -gt 0){ return [pscustomobject]@{Applicable=$true;Reason='Live Intel Innovation Platform Framework device(s) detected; ASUS IPF package remains eligible despite incomplete catalog metadata';Family=$family} }
        return [pscustomobject]@{Applicable=$false;Reason='No live Intel Innovation Platform Framework device was found in the STAGE 06 baseline';Family=$family}
    }
    if($family -eq 'Realtek LAN'){
        $realtekDevices=@($allDevices | Where-Object {
            $blob="$($_.Name) $($_.Manufacturer) $($_.PNPDeviceID) $($_.HardwareID)"
            $blob -match '(?i)Realtek|VEN_10EC&DEV_(8168|8125)|RTL8111H|RTL8125D'
        })
        if($pkgText -match '(?i)RTL8111H'){
            $hit=@($realtekDevices | Where-Object { "$($_.Name) $($_.PNPDeviceID) $($_.HardwareID)" -match '(?i)RTL8111H|VEN_10EC&DEV_8168' })
            if($hit.Count -gt 0){ return [pscustomobject]@{Applicable=$true;Reason='CRITICAL Realtek RTL8111H package explicitly matched the live RTL8111H/PCI DEV_8168 controller';Family=$family} }
            return [pscustomobject]@{Applicable=$false;Reason='RTL8111H package retained in catalog but the live controller is not RTL8111H/DEV_8168';Family=$family}
        }
        if($pkgText -match '(?i)RTL8125D'){
            $hit=@($realtekDevices | Where-Object { "$($_.Name) $($_.PNPDeviceID) $($_.HardwareID)" -match '(?i)RTL8125D|VEN_10EC&DEV_8125' })
            if($hit.Count -gt 0){ return [pscustomobject]@{Applicable=$true;Reason='CRITICAL Realtek RTL8125D package explicitly matched the live RTL8125D/PCI DEV_8125 controller';Family=$family} }
            return [pscustomobject]@{Applicable=$false;Reason='RTL8125D package retained in catalog but the live controller is not RTL8125D/DEV_8125';Family=$family}
        }
        if($realtekDevices.Count -gt 0){ return [pscustomobject]@{Applicable=$true;Reason='CRITICAL Realtek LAN package matched a live Realtek Ethernet controller';Family=$family} }
    }

    if($family -eq 'Intel Rapid Storage/VMD'){
        $storageDevices=@($allDevices | Where-Object {
            $blob="$($_.Name) $($_.Manufacturer) $($_.PNPDeviceID) $($_.HardwareID)"
            $blob -match '(?i)Intel.*(Rapid Storage|VMD|Volume Management)|VEN_8086&DEV_(467F|7D0B|7D0C|7D0F|7D60|7D63|7D65)|SCSIAdapter'
        })
        if($storageDevices.Count -gt 0){ return [pscustomobject]@{Applicable=$true;Reason='CRITICAL Intel IRST/VMD package matched a live Intel storage/VMD controller';Family=$family} }
        return [pscustomobject]@{Applicable=$false;Reason='Intel IRST package retained in catalog, but no live Intel VMD/IRST storage controller was detected';Family=$family}
    }

    # Exact hardware-ID association has highest precedence for all other driver families.
    if($pkgIds.Count -gt 0){
        foreach($d in $allDevices){
            $did=@(Get-DeviceHardwareIds -Device $d)
            foreach($pid in $pkgIds){
                foreach($didOne in $did){
                    if($didOne -and ($didOne -ieq $pid -or $didOne -imatch ('^'+[regex]::Escape($pid)+'$'))){
                        return [pscustomobject]@{Applicable=$true;Reason="Exact package hardware ID '$pid' matched live device '$($d.Name)'";Family=$family}
                    }
                    # For PCI IDs, allow a package to omit subsystem while retaining exact VEN/DEV.
                    if($pid -match '(?i)VEN_[0-9A-F]{4}&DEV_[0-9A-F]{4}' -and $didOne -match ('(?i)'+[regex]::Escape($Matches[0]))){
                        return [pscustomobject]@{Applicable=$true;Reason="PCI VEN/DEV package hardware ID matched live device '$($d.Name)'";Family=$family}
                    }
                }
            }
        }
        return [pscustomobject]@{Applicable=$false;Reason="Package exposes hardware ID(s) [$($pkgIds -join ', ')] but none matched the live PnP inventory";Family=$family}
    }

    # Known OEM variants without explicit IDs in the catalog are still tied to the actual controller.
    $pkgText="$($Package.Title) $($Package.Category)"
    if($pkgText -match '(?i)RTL8111H'){ $hit=@($allDevices|Where-Object{("$($_.Name) $($_.PNPDeviceID)" -match '(?i)RTL8111H|VEN_10EC&DEV_8168')}); if($hit.Count -eq 0){return [pscustomobject]@{Applicable=$false;Reason='RTL8111H package has no matching live controller';Family='Realtek LAN'}} }
    if($pkgText -match '(?i)RTL8125D'){ $hit=@($allDevices|Where-Object{("$($_.Name) $($_.PNPDeviceID)" -match '(?i)RTL8125D|VEN_10EC&DEV_8125')}); if($hit.Count -eq 0){return [pscustomobject]@{Applicable=$false;Reason='RTL8125D package has no matching live controller';Family='Realtek LAN'}} }

    # For driver packages with no explicit hardware ID, associate by component family/vendor
    # against the live device inventory. This is intentionally broader than exact IDs so ASUS
    # packages whose catalog metadata omits INF IDs are not lost.
    $nameBlob=(($allDevices|ForEach-Object{"$($_.Name) $($_.Manufacturer) $($_.PNPDeviceID)"}) -join ' | ')
    $familyPatterns=@{
        'Realtek LAN'='Realtek.*(LAN|Ethernet|Network)|Ethernet.*Realtek|PCI.*VEN_10EC';
        'Intel Rapid Storage/VMD'='Intel.*(Rapid Storage|VMD|Volume Management)|VEN_8086&DEV_.*(467F|7D0B|7D0C|7D0F|7D60|7D63|7D65)';
        'AMD Graphics'='AMD.*(Radeon|Graphics|Display|VGA)|ATI.*(Radeon|Graphics|Display|VGA)|Radeon|VEN_1002';
        'Intel Graphics'='Intel.*(Graphics|Display|Arc)|VEN_8086&DEV_7D67';
        'Intel Platform Monitoring'='Intel.*Platform Monitoring|PMT';
        'Intel Platform Power'='Intel.*Platform Power|PPM';
        'Intel Serial IO'='Intel.*Serial IO';
        'Intel Dynamic Tuning'='Intel.*Dynamic Tuning|DTT';
        'Intel Trusted Execution Technology'='Intel.*(Execution Technology|Trusted Execution Technology|TXT)|TXT';
        'Intel Management Engine'='Intel.*(Management Engine|CSME|MEI)';
        'Intel VPU'='Intel.*VPU|Vision Processing';
        'Intel GNA'='Intel.*Gaussian|GNA';
        'Intel Smart Sound'='Intel.*(Smart Sound|SST)';
        'Bluetooth'='Bluetooth';
        'Wireless LAN'='Wireless|WLAN|Wi-?Fi';
        'NVIDIA Graphics'='NVIDIA.*(Graphics|Display)|GeForce|VEN_10DE';
        'Audio'='Audio|Sound';
        'Touchpad'='Touchpad|Precision TouchPad';
        'Camera/IR'='Camera|Webcam|IR Camera';
        'Card Reader'='Card Reader|Realtek.*Card';
        'Thunderbolt'='Thunderbolt';
        'USB'='USB';
        'Chipset'='Chipset|PCI Root|SMBus|System device'
    }
    if($family -and $familyPatterns.ContainsKey($family) -and $nameBlob -match $familyPatterns[$family]){
        return [pscustomobject]@{Applicable=$true;Reason="Live hardware matches component family '$family'";Family=$family}
    }
    # Model-wide ASUS driver packages with no explicit device metadata remain eligible; their
    # own installer/INF performs the final device match. We still record that no exact ID was exposed.
    return [pscustomobject]@{Applicable=$true;Reason='Official ASUS package has no explicit hardware ID metadata; final INF/installer device match remains authoritative';Family=$family}
}

function Test-InstalledDriverForPackage {
    param([Parameter(Mandatory)]$Package,[Parameter(Mandatory)]$Driver)
    $wanted=Convert-ToComparableVersion ([string]$Package.Version)
    $releaseDate=$null;try{if([string]$Package.ReleaseDate){$releaseDate=[datetime]$Package.ReleaseDate}}catch{}
    $have=Convert-ToComparableVersion ([string]$Driver.DriverVersion)
    $haveDate=$null;try{if([string]$Driver.DriverDate){$haveDate=[datetime]$Driver.DriverDate}}catch{}
    if($wanted -and $have -and $have -ge $wanted){return $true}
    if($releaseDate -and $haveDate -and $haveDate -ge $releaseDate){return $true}
    return $false
}

function Test-AsusPackageAlreadySatisfied {
    param(
        [Parameter(Mandatory)]$Package,
        [Parameter(Mandatory)]$InstalledDrivers,
        [Parameter(Mandatory)]$InstalledSoftware
    )
    $title=[string]$Package.Title
    $wanted=Convert-ToComparableVersion ([string]$Package.Version)
    $releaseDate=$null
    try { if([string]$Package.ReleaseDate){$releaseDate=[datetime]$Package.ReleaseDate} } catch {}

    # Legacy association logic retained from earlier installer revisions: every driver package is first associated with the actual live hardware.
    # This prevents a different controller/variant from satisfying the package and
    # prevents the same driver family from being installed repeatedly after reboot.
    $assoc=Test-DriverPackageHardwareAssociation -Package $Package -Devices @($script:CurrentLiveDevices) -InstalledDrivers $InstalledDrivers
    if(-not $assoc.Applicable -and (Test-PackageLooksLikeDriver -Package $Package)){
        return [pscustomobject]@{Satisfied=$true;Reason="Not applicable to live hardware: $($assoc.Reason)";Device=''}
    }

    # v28 authoritative family/version reconciliation. This is intentionally before
    # the older title-pattern fallback so VPU, NumberPad and similar packages are
    # satisfied from the actual device family rather than a fragile display-name regex.
    $strong=Test-InstalledComponentSatisfiesAsusPackage -Package $Package -InstalledDrivers $InstalledDrivers -InstalledSoftware $InstalledSoftware
    if($strong.Satisfied){ return $strong }

    # v28 final universal driver gate. The selected ASUS package must not be launched
    # merely because its catalog row is new. If Windows already reports a matching
    # installed driver at the same/newer version or release date, the package is done.
    $universal=Test-InstalledDriverMatchesAsusPackage -Package $Package -InstalledDrivers $InstalledDrivers
    if($universal.Satisfied){ return $universal }

    # Build a conservative component-specific match.  The important rule is that a
    # package is considered installed only when the live Windows device inventory
    # contains the corresponding hardware/component, not merely because another
    # package from the same vendor is present.
    $patterns=@()
    $variantPattern=$null
    switch -Regex ($title) {
        'Realtek.*LAN|LAN Driver' {
            $patterns+=@('Realtek.*LAN|Ethernet|Realtek.*(2\.5GbE|PCIe|Gaming)')
            if($title -match '(?i)RTL8111H'){$variantPattern='RTL8111H|DEV_8168'}
            elseif($title -match '(?i)RTL8125D'){$variantPattern='RTL8125D|DEV_8125'}
            break
        }
        'Intel.*Rapid Storage|\bIRST\b|Rapid Storage|\bRST\b|VMD|Volume Management' {
            $patterns+=@('Rapid Storage|RST|VMD|Volume Management Device|Intel.*Storage')
            break
        }
        'Intel.*Graphic|Intel Graphic driver|Intel.*Display' {$patterns+=@('Intel.*Graphics|Intel.*Graphic|Intel.*Display');break}
        'Platform.*Monitoring|PMT' {$patterns+=@('Platform Monitoring|PMT');break}
        'Platform Power Management|PPM' {$patterns+=@('Platform Power Management|PPM');break}
        'Serial IO' {$patterns+=@('Serial IO|Serial I/O');break}
        'Dynamic Tuning|DTT' {$patterns+=@('Dynamic Tuning|DTT');break}
        'Converged Security|Management Engine|CSME|MEI' {$patterns+=@('Converged Security|Management Engine|CSME|MEI');break}
        'VPU|Vision Processing|NPU' {$patterns+=@('Intel.*(VPU|AI Boost|Neural Processing|NPU)|Vision Processing|\bNPU\b|\bVPU\b');break}
        'Gaussian|GNA' {$patterns+=@('Gaussian|GNA');break}
        'Smart Sound|SST' {$patterns+=@('Smart Sound|SST');break}
        'Bluetooth' {$patterns+=@('Bluetooth');break}
        'NVIDIA.*Graphic|NVIDIA.*Display' {$patterns+=@('NVIDIA.*(Graphic|Display)|GeForce');break}
        'Audio' {$patterns+=@('Audio|Sound');break}
        'Touchpad|Precision TouchPad' {$patterns+=@('Touchpad|Precision TouchPad');break}
        default {$patterns+=@([regex]::Escape(($title -replace '\b(driver|software|package|utility)\b','').Trim()))}
    }

    foreach($d in @($InstalledDrivers)){
        $blob="$($d.DeviceName) $($d.Manufacturer) $($d.DriverProvider) $($d.InfName) $($d.DeviceID) $($d.HardwareID) $($d.DeviceClass)"
        $match=$false
        foreach($pat in $patterns){if($blob -match $pat){$match=$true;break}}
        if(-not $match){continue}
        if($variantPattern -and $blob -notmatch $variantPattern){continue}

        # A driver with a healthy live device record is already the installed component.
        # Prefer a comparable version, but ASUS package version strings and Windows
        # DriverVersion strings are not always expressed in the same numbering scheme.
        $have=Convert-ToComparableVersion ([string]$d.DriverVersion)
        if($wanted -and $have -and $have -ge $wanted){
            return [pscustomobject]@{Satisfied=$true;Reason="Installed driver $($d.DriverVersion) on '$($d.DeviceName)' >= ASUS package $($Package.Version)";Device=$d.DeviceName}
        }

        # For Realtek and some other OEM packages the ASUS package version is an
        # ASUS release/build identifier rather than the Windows DriverVersion. In
        # that case compare the actual installed driver date with the ASUS release date.
        $haveDate=$null
        try { if([string]$d.DriverDate){$haveDate=[datetime]$d.DriverDate} } catch {}
        if($releaseDate -and $haveDate -and $haveDate -ge $releaseDate){
            return [pscustomobject]@{Satisfied=$true;Reason="Installed live driver '$($d.DeviceName)' dated $($haveDate.ToString('yyyy-MM-dd')) is not older than ASUS package release $($releaseDate.ToString('yyyy-MM-dd'))";Device=$d.DeviceName}
        }

        if($script:UPnPDevicesInstall -and ((-not $wanted) -or (-not $have)) -and (-not $releaseDate -or -not $haveDate)){
            return [pscustomobject]@{Satisfied=$true;Reason="A matching driver is already installed on '$($d.DeviceName)', but the package/installed version cannot be compared safely; refusing an unverified update.";Device=$d.DeviceName}
        }

        # If neither version representation is comparable, do not falsely declare a
        # newer package satisfied; continue searching other matching devices.
    }

    # Software packages are reconciled independently of PnP drivers.
    $softwareNeedles=@()
    if($title -match '(?i)Armoury Crate'){$softwareNeedles+=@('Armoury Crate','ASUS Framework Service')}
    elseif($title -match '(?i)MyASUS'){$softwareNeedles+=@('MyASUS')}
    elseif($title -match '(?i)GlideX'){$softwareNeedles+=@('GlideX')}
    elseif($title -match '(?i)NVIDIA Control Panel'){$softwareNeedles+=@('NVIDIA Control Panel')}
    elseif($title -match '(?i)Intel Graphics Software'){$softwareNeedles+=@('Intel Graphics Software')}
    if($softwareNeedles.Count -gt 0){
        foreach($sw in @($InstalledSoftware)){
            foreach($needle in $softwareNeedles){
                if([string]$sw.DisplayName -match [regex]::Escape($needle)){
                    $have=Convert-ToComparableVersion ([string]$sw.DisplayVersion)
                    if(-not $wanted -or ($have -and $have -ge $wanted)){
                        return [pscustomobject]@{Satisfied=$true;Reason="Installed software '$($sw.DisplayName)' $($sw.DisplayVersion) satisfies package";Device=$sw.DisplayName}
                    }
                }
            }
        }
    }
    return [pscustomobject]@{Satisfied=$false;Reason='No matching installed component at or above the package release/version';Device=''}
}

function Export-ResumeReconciliation {
    param([Parameter(Mandatory)]$Packages,[Parameter(Mandatory)]$InstalledDrivers,[Parameter(Mandatory)]$InstalledSoftware)

    # Diagnostic only: this report must NEVER be allowed to terminate Stage 07B.
    $rows=New-Object System.Collections.Generic.List[object]
    $n=0
    foreach($p in @($Packages)){
        $n++
        try{
            $r=Test-AsusPackageAlreadySatisfied -Package $p -InstalledDrivers @($InstalledDrivers) -InstalledSoftware @($InstalledSoftware)
            [void]$rows.Add([pscustomobject]@{
                Title=[string]$p.Title
                Version=[string]$p.Version
                TargetArchitecture=[string]$p.TargetArchitecture
                ArchitectureRank=$p.ArchitectureRank
                IsDriverPackage=[bool]$p.IsDriverPackage
                Category=[string]$p.Category
                DownloadUrl=[string]$p.DownloadUrl
                InstalledSatisfied=[bool]$r.Satisfied
                Reason=[string]$r.Reason
                MatchedComponent=[string]$r.Device
            })
        }catch{
            Write-Log ("Resume reconciliation skipped package #{0} '{1}': {2}" -f $n,[string]$p.Title,$_.Exception.Message) 'WARN'
            [void]$rows.Add([pscustomobject]@{
                Title=[string]$p.Title
                Version=[string]$p.Version
                TargetArchitecture=[string]$p.TargetArchitecture
                ArchitectureRank=$p.ArchitectureRank
                IsDriverPackage=[bool]$p.IsDriverPackage
                Category=[string]$p.Category
                DownloadUrl=[string]$p.DownloadUrl
                InstalledSatisfied=$false
                Reason='Reconciliation error; main installer gate will evaluate this package'
                MatchedComponent=''
            })
        }
    }
    try{
        $path=Join-Path $DownloadRoot 'Resume-Reconciliation.csv'
        @($rows.ToArray()) | Export-Csv -NoTypeInformation -Encoding UTF8 -LiteralPath $path
        Write-Log "Resume reconciliation written: $path" 'OK'
    }catch{
        Write-Log "Resume reconciliation report could not be written; continuing installer: $($_.Exception.Message)" 'WARN'
    }
}

function Get-AsusPackageBatchState {
    $file=Join-Path $script:DownloadRoot 'ASUS-Package-Reboot-Batch-State.json'
    $boot=Get-BootMarker
    if(Test-Path $file){
        try{
            $x=Get-Content -LiteralPath $file -Raw -ErrorAction Stop|ConvertFrom-Json
            if([string]$x.BootMarker -eq $boot){return [pscustomobject]@{BootMarker=$boot;PendingReboot=[bool]$x.PendingReboot;PackagesSinceReboot=[int]$x.PackagesSinceReboot;Path=$file}}
            if([bool]$x.PendingReboot -or [int]$x.PackagesSinceReboot -gt 0){Write-Log "Confirmed Windows boot change. Consuming prior reboot marker and resetting five-install counter (previous count $([int]$x.PackagesSinceReboot))." 'OK'}
        }catch{Write-Log 'Reboot batch state was malformed; starting a clean counter for this confirmed boot and retaining the original file as .corrupt.' 'WARN';try{Copy-Item $file ($file+'.corrupt') -Force}catch{}}
    }
    $state=[pscustomobject]@{BootMarker=$boot;PendingReboot=$false;PackagesSinceReboot=0;Path=$file}
    Save-AsusPackageBatchState -State $state
    return $state
}

function Save-AsusPackageBatchState {
    param([Parameter(Mandatory)]$State)
    $State | Select-Object BootMarker,PendingReboot,PackagesSinceReboot | ConvertTo-Json | Set-Content -LiteralPath $State.Path -Encoding UTF8
}

function Register-LogonResumeTask {
    param([ValidateSet('ApplyTweaks','uPNPDevicesInstall')][string]$RunMode=$script:SelectedRunMode)
    # Register a one-shot per-user logon task. Task Scheduler starts the script directly
        # with the user's highest interactive token, so no non-elevated PowerShell launcher
        # is needed and the script resumes in the same explicit run mode.
    try {
        # Replace this helper's previous continuation tasks/batches so an older task
        # cannot start the other run mode beside the current five-install continuation.
        try {
            Get-ScheduledTask -ErrorAction SilentlyContinue |
                Where-Object { $_.TaskName -match '^ROG-G635LW-Installer-v\d+-Resume$' } |
                Unregister-ScheduledTask -Confirm:$false -ErrorAction SilentlyContinue
        } catch {}
        try {
            $startupDir=Join-Path $TargetUserRoot 'AppData\Roaming\Microsoft\Windows\Start Menu\Programs\Startup'
            if(Test-Path -LiteralPath $startupDir){
                Get-ChildItem -LiteralPath $startupDir -Filter 'ROG-G635LW-Installer-v*-Resume.bat' -File -ErrorAction SilentlyContinue |
                    Remove-Item -Force -ErrorAction SilentlyContinue
            }
        } catch {}

        $source=(Resolve-Path -LiteralPath $PSCommandPath -ErrorAction Stop).Path
        $resumeScript=$StableScript
        if(-not (Test-Path -LiteralPath $resumeScript) -or ((Get-FileHash -LiteralPath $source -Algorithm SHA256).Hash -ne (Get-FileHash -LiteralPath $resumeScript -Algorithm SHA256 -ErrorAction SilentlyContinue).Hash)){
            New-Item -ItemType Directory -Force -Path (Split-Path -Parent $resumeScript) -ErrorAction Stop | Out-Null
            Copy-Item -LiteralPath $source -Destination $resumeScript -Force -ErrorAction Stop
        }

        $powerShellExe=Join-Path $env:SystemRoot 'System32\WindowsPowerShell\v1.0\powershell.exe'
        $modeSwitch=if($RunMode -eq 'uPNPDevicesInstall'){'-uPNPDevicesInstall'}else{'-ApplyTweaks'}
        $actionArguments='-NoProfile -ExecutionPolicy Bypass -File "{0}" -Resume {1}' -f $resumeScript,$modeSwitch
        if($RunMode -eq 'uPNPDevicesInstall' -and $script:ForceOfflineInstall){$actionArguments+=' -Force'}
        if($RunMode -eq 'ApplyTweaks'){$actionArguments+=' -EnableDiagnosticReport'}
        $action=New-ScheduledTaskAction -Execute $powerShellExe -Argument $actionArguments -WorkingDirectory (Split-Path -Parent $resumeScript)
        $trigger=New-ScheduledTaskTrigger -AtLogOn -User $TargetUserPrincipal
        $principal=New-ScheduledTaskPrincipal -UserId $TargetUserPrincipal -LogonType Interactive -RunLevel Highest
        $settings=New-ScheduledTaskSettingsSet -MultipleInstances IgnoreNew -StartWhenAvailable -AllowStartIfOnBatteries -DontStopIfGoingOnBatteries -ExecutionTimeLimit ([TimeSpan]::Zero)
        $task=New-ScheduledTask -Action $action -Trigger $trigger -Principal $principal -Settings $settings
        Register-ScheduledTask -TaskName $TaskName -InputObject $task -Force -ErrorAction Stop | Out-Null

        Write-Log "Single elevated logon resume task registered for ${RunMode}: $TaskName" 'OK'
        $resumeCommand="-Resume $modeSwitch";if($RunMode -eq 'uPNPDevicesInstall' -and $script:ForceOfflineInstall){$resumeCommand+=' -Force'}
        Write-Log "The next interactive Windows logon will directly start one elevated PowerShell instance with ${resumeCommand}: $resumeScript" 'OK'
        return $true
    } catch {
        try { Unregister-ScheduledTask -TaskName $TaskName -Confirm:$false -ErrorAction SilentlyContinue } catch {}
        Write-Log "Could not register the elevated -Resume logon task '$TaskName': $($_.Exception.Message)" 'ERROR'
        return $false
    }
}
function Request-BatchedReboot {
    param([Parameter(Mandatory)]$BatchState)
    Write-Log 'The five-install progress checkpoint was reached. It saves installation progress only; it does not request, schedule, or assume a Windows restart.' 'INFO'
    Save-AsusPackageBatchState -State $BatchState
    return $false
}


function Invoke-FiveInstallRebootGate {
    param(
        [Parameter(Mandatory)]$BatchState,
        [Parameter(Mandatory)][string]$InstalledItemTitle
    )

    if($script:UPnPDevicesInstall){
        $checkpoint=Get-PnPInstallCheckpoint
        return [bool]$checkpoint.RebootPending
    }

    # Count successful top-level installation events only. Downloads, skipped packages,
    # failed/cancelled installers and already-installed detections do not consume a slot.
    $BatchState.PackagesSinceReboot = [int]$BatchState.PackagesSinceReboot + 1
    Save-AsusPackageBatchState -State $BatchState
    Write-Log "INSTALLATION COUNTER: '$InstalledItemTitle' completed successfully. $($BatchState.PackagesSinceReboot)/$MaxPackagesBetweenReboots installation events completed since the last manually completed Windows restart." 'OK'

    if($BatchState.PackagesSinceReboot -lt $MaxPackagesBetweenReboots -or ($BatchState.PackagesSinceReboot % $MaxPackagesBetweenReboots) -ne 0){
        return $false
    }

    # Full mode retains its existing progress-only counter policy.
    $null=Request-BatchedReboot -BatchState $BatchState
    return $false
}


function Test-AsusPackageApplicableToLiveHardware {
    param([Parameter(Mandatory)]$Package,[Parameter(Mandatory)]$Devices,[Parameter(Mandatory)]$InstalledDrivers)
    # Legacy association logic retained from earlier installer revisions: apply the same hardware-ID + component-family association to every ASUS
    # driver package, not just the Realtek variants. Non-driver software remains eligible
    # here and is subsequently governed by companion/software prerequisites.
    $assoc=Test-DriverPackageHardwareAssociation -Package $Package -Devices $Devices -InstalledDrivers $InstalledDrivers
    if(-not $assoc.Applicable){
        Write-Log "HARDWARE ASSOCIATION: '$($Package.Title)' rejected before download: $($assoc.Reason)" 'INFO'
        return $false
    }
    Write-Log "HARDWARE ASSOCIATION: '$($Package.Title)' => applicable. $($assoc.Reason)" 'INFO'
    return $true
}


function Get-PackageLogicalInstallKey {
    param([Parameter(Mandatory=$true)]$Package)

    try {
        $isDriver=$false
        try { $isDriver=[bool](Test-PackageLooksLikeDriver -Package $Package) } catch {}

        if($isDriver){
            $family=''
            try { $family=[string](Get-PackageComponentFamily -Package $Package) } catch {}
            if(-not $family){ $family='UnknownDriver' }

            # Use safe string metadata only for the primary logical key. Hardware-ID
            # extraction remains available elsewhere for authoritative applicability,
            # but is deliberately NOT called here because catalog Raw objects can vary
            # in type under Windows PowerShell 5.1.
            $title=[string]$Package.Title
            $category=[string]$Package.Category
            # Do not include DownloadUrl in the logical key: ASUS changes URLs/file names between releases.
            $identity=($title+' '+$category)
            $identity=$identity -replace '(?i)\b(v?\d+(?:\.\d+){1,5})\b',' '
            $identity=$identity -replace '[^A-Za-z0-9]+',' '
            $identity=($identity -replace '\s+',' ').Trim().ToLowerInvariant()

            return ('DRIVER|{0}|{1}' -f $family.ToLowerInvariant(),$identity)
        }

        $title=[string]$Package.Title
        if(-not $title){$title=[string]$Package.Name}
        $title=$title -replace '(?i)\b(ASUS|ROG|Driver|Drivers|Software|Package|Utility|Utilities)\b',' '
        $title=$title -replace '(?i)\b(v?\d+(?:\.\d+){1,4})\b',' '
        $title=$title -replace '[^A-Za-z0-9]+',' '
        $title=($title -replace '\s+',' ').Trim().ToLowerInvariant()
        if(-not $title){$title='unknown software'}
        return ('SOFTWARE|{0}' -f $title)
    }
    catch {
        # Never let a logical-key problem terminate the entire installer.
        $fallback=([string]$Package.Title+' '+[string]$Package.Category)
        $fallback=$fallback -replace '[^A-Za-z0-9]+',' '
        $fallback=($fallback -replace '\s+',' ').Trim().ToLowerInvariant()
        if(-not $fallback){$fallback='unknown package'}
        Write-Log ("PACKAGE KEY FALLBACK: unable to fully classify '{0}': {1}" -f [string]$Package.Title,$_.Exception.Message) 'WARN'
        return ('FALLBACK|{0}' -f $fallback)
    }
}

function Select-BestAsusPackageCandidates {
    param([Parameter(Mandatory=$true)]$Packages)

    # Hashtable-of-arrays implementation. This avoids the .NET generic List<T> and
    # Sort-Object comparer paths that caused "Argument types do not match" on the
    # previous Windows PowerShell run.
    $groups=@{}

    foreach($pkg in @($Packages)){
        try {
            $key=[string](Get-PackageLogicalInstallKey -Package $pkg)
            if(-not $key){$key='FALLBACK|unknown package'}

            if(-not $groups.ContainsKey($key)){
                $groups[$key]=@()
            }
            $groups[$key]=@($groups[$key]) + @($pkg)
        }
        catch {
            # A catalog entry that cannot be grouped is retained as a unique target
            # rather than killing the entire ASUS phase.
            $uniqueKey=('UNIQUE|'+[guid]::NewGuid().ToString('N'))
            $groups[$uniqueKey]=@($pkg)
            Write-Log ("PACKAGE DEDUP FALLBACK: retaining '{0}' as unique candidate: {1}" -f [string]$pkg.Title,$_.Exception.Message) 'WARN'
        }
    }

    $selected=@()

    foreach($key in @($groups.Keys)){
        $candidates=@($groups[$key])
        if($candidates.Count -le 1){
            $selected=@($selected)+@($candidates[0])
            continue
        }

        # Prefer native x64, then ARM64, x86, and neutral packages. Within the preferred
        # architecture choose the highest comparable driver version, then newest ASUS release date.
        $winner=$candidates[0]
        $winnerArch=0; try{$winnerArch=[int]$winner.ArchitectureRank}catch{}
        $winnerVersion=$null
        try{$winnerVersion=Convert-ToComparableVersion ([string]$winner.Version)}catch{}
        $winnerDate=$null
        try{if([string]$winner.ReleaseDate){$winnerDate=[datetime]$winner.ReleaseDate}}catch{}
        if($candidates.Count -gt 1){
            for($i=1;$i -lt $candidates.Count;$i++){
                $candidate=$candidates[$i]
                $ca=0;try{$ca=[int]$candidate.ArchitectureRank}catch{}
                $cv=$null;try{$cv=Convert-ToComparableVersion ([string]$candidate.Version)}catch{}
                $cd=$null;try{if([string]$candidate.ReleaseDate){$cd=[datetime]$candidate.ReleaseDate}}catch{}
                $take=$false
                if($ca -gt $winnerArch){$take=$true}
                elseif($ca -eq $winnerArch){
                    if($cv -and -not $winnerVersion){$take=$true}
                    elseif($cv -and $winnerVersion -and $cv -gt $winnerVersion){$take=$true}
                    elseif(-not $cv -and -not $winnerVersion -and $cd -and -not $winnerDate){$take=$true}
                    elseif($cd -and $winnerDate -and $cd -gt $winnerDate){$take=$true}
                }
                if($take){$winner=$candidate;$winnerArch=$ca;$winnerVersion=$cv;$winnerDate=$cd}
            }
        }

        $selected=@($selected)+@($winner)

        foreach($loser in @($candidates)){
            if([object]::ReferenceEquals($loser,$winner)){continue}
            Write-Log ("PACKAGE DEDUPLICATION: suppressing older/duplicate candidate '{0}' {1}; selected '{2}' {3} for logical target '{4}'." -f `
                [string]$loser.Title,[string]$loser.Version,[string]$winner.Title,[string]$winner.Version,$key) 'OK'
        }
    }

    return @($selected)
}

function Get-IntelVpuPnpDriverState {
    # Win32_PnPSignedDriver can omit/rename some NPU/VPU records on newer Intel
    # platforms. Query live PnP properties independently before allowing the ASUS
    # VPU installer to launch.
    #
    # v89 FIX: Do not wrap a .NET Generic.List[object] in PowerShell's @() operator.
    # Windows PowerShell 5.1 can throw "Argument types do not match" while adapting
    # that collection. Use a native PowerShell array and emit each record normally.
    # The device/version/status checks below are intentionally unchanged.
    $rows = @()

    if(-not (Get-Command Get-PnpDevice -ErrorAction SilentlyContinue) -or
       -not (Get-Command Get-PnpDeviceProperty -ErrorAction SilentlyContinue)) {
        return
    }

    $devices = @()
    try {
        $devices = @(Get-PnpDevice -PresentOnly -ErrorAction Stop | Where-Object {
            $blob = "$($_.FriendlyName) $($_.Manufacturer) $($_.InstanceId)"
            $blob -match '(?i)Intel.*(AI Boost|VPU|NPU|Neural Processing|Vision Processing)|\b(AI Boost|VPU|NPU)\b'
        })
    } catch {
        return
    }

    foreach($device in $devices) {
        $version = ''
        $date = ''
        $inf = ''
        $manufacturer = [string]$device.Manufacturer

        try {
            $p = Get-PnpDeviceProperty -InstanceId ([string]$device.InstanceId) -KeyName 'DEVPKEY_Device_DriverVersion' -ErrorAction Stop
            if($p -and $null -ne $p.Data) { $version = [string]$p.Data }
        } catch {}
        try {
            $p = Get-PnpDeviceProperty -InstanceId ([string]$device.InstanceId) -KeyName 'DEVPKEY_Device_DriverDate' -ErrorAction Stop
            if($p -and $null -ne $p.Data) { $date = [string]$p.Data }
        } catch {}
        try {
            $p = Get-PnpDeviceProperty -InstanceId ([string]$device.InstanceId) -KeyName 'DEVPKEY_Device_DriverInfPath' -ErrorAction Stop
            if($p -and $null -ne $p.Data) { $inf = [string]$p.Data }
        } catch {}

        $rows += [pscustomobject]@{
            DeviceName    = [string]$device.FriendlyName
            Manufacturer  = $manufacturer
            DeviceID      = [string]$device.InstanceId
            DriverVersion = $version
            DriverDate    = $date
            InfName       = $inf
            Status        = [string]$device.Status
        }
    }

    # Return a plain array; the caller already wraps the result with @().
    return $rows
}

function Test-InstalledDriverMatchesAsusPackage {
    param(
        [Parameter(Mandatory)]$Package,
        [Parameter(Mandatory)]$InstalledDrivers
    )

    $family=Get-PackageComponentFamily -Package $Package
    $pkgIds=@(Get-PackageHardwareIds -Package $Package | ForEach-Object {[string]$_})
    $title=[string]$Package.Title
    $category=[string]$Package.Category
    $pkgBlob="$title $category".Trim()

    # Build useful title tokens while removing words that occur in nearly every ASUS
    # catalog entry. These tokens are only a fallback after hardware-ID/family matching.
    $tokens=@(
        ($pkgBlob -replace '(?i)\b(ASUS|ROG|Driver|Drivers|Software|Package|Utility|Utilities|Version|V\d+(?:\.\d+){1,3}|Windows|Win10|Win11|x64|64bit|64-bit|32bit|32-bit)\b',' ') `
        -replace '[^A-Za-z0-9]+',' ' -split '\s+' |
        Where-Object { $_.Length -ge 3 } |
        Select-Object -Unique
    )

    $wanted=Convert-ToComparableVersion ([string]$Package.Version)
    $releaseDate=$null
    try { if([string]$Package.ReleaseDate){$releaseDate=[datetime]$Package.ReleaseDate} } catch {}

    foreach($d in @($InstalledDrivers)){
        $deviceBlob="$($d.DeviceName) $($d.Manufacturer) $($d.DriverProvider) $($d.InfName) $($d.DeviceID) $($d.HardwareID) $($d.DeviceClass)"
        $hardwareMatched=$false
        $familyMatched=$false
        $tokenMatched=$false

        # 1) Exact/compatible hardware identity is authoritative.
        if($pkgIds.Count -gt 0){
            foreach($pid in $pkgIds){
                if(-not $pid){continue}
                if($deviceBlob -match [regex]::Escape($pid)){
                    $hardwareMatched=$true;break
                }
                # PCI package IDs may contain SUBSYS/REV details while Windows' installed
                # record only exposes the base VEN/DEV. Match the base identity as well.
                if($pid -match '(?i)(VEN_[0-9A-F]{4}&DEV_[0-9A-F]{4})'){
                    if($deviceBlob -match [regex]::Escape($Matches[1])){
                        $hardwareMatched=$true;break
                    }
                }
            }
        }

        # v45: Realtek variant safety. RTL8111H and RTL8125D share the same
        # component family, but must never satisfy each other's ASUS package.
        $variantCompatible=$true
        if($pkgBlob -match '(?i)RTL8111H'){
            $variantCompatible=($deviceBlob -match '(?i)RTL8111H|VEN_10EC&DEV_8168')
        } elseif($pkgBlob -match '(?i)RTL8125D'){
            $variantCompatible=($deviceBlob -match '(?i)RTL8125D|VEN_10EC&DEV_8125')
        }
        if(-not $variantCompatible){ continue }

        # 2) Component-family identity catches ASUS packages whose catalog metadata
        # does not expose INF hardware IDs (common for Intel platform packages).
        if($family){
            $df=Get-DeviceComponentFamily -Device ([pscustomobject]@{
                Name=[string]$d.DeviceName
                Manufacturer=[string]$d.Manufacturer
                PNPDeviceID=[string]$d.DeviceID
                HardwareID=[string]$d.HardwareID
            })
            if($df -eq $family){$familyMatched=$true}
        }

        # 3) Generic vendor/title fallback. This is deliberately conservative:
        # require at least one distinctive token and, for multi-token titles, two hits.
        if($tokens.Count -gt 0){
            $hits=0
            foreach($tok in $tokens){
                if($deviceBlob -match [regex]::Escape($tok)){ $hits++ }
            }
            $minimum=if($tokens.Count -ge 2){2}else{1}
            if($hits -ge $minimum){$tokenMatched=$true}
        }

        # v84 anti-cross-family correction: a broad/shared hardware ID must not let
        # an unrelated Intel device (for example Smart Sound) satisfy a different
        # known family such as Dynamic Tuning, GNA, IRST, TXT, or VPU. For recognized
        # families, accept a family match; accept a hardware-ID match only when the
        # installed record itself has no identifiable component family. This retains
        # exact-ID support for unnamed devices without cross-satisfying known families.
        if($family){
            if(-not $familyMatched){
                if(-not ($hardwareMatched -and -not $df)){continue}
            }
        } elseif(-not ($hardwareMatched -or $familyMatched -or $tokenMatched)){continue}

        $have=Convert-ToComparableVersion ([string]$d.DriverVersion)
        $haveDate=$null
        try { if([string]$d.DriverDate){$haveDate=[datetime]$d.DriverDate} } catch {}

        # Version/date reconciliation follows Windows' own selection model: for equal
        # hardware matches, date precedes version. We nevertheless require both to be
        # non-conflicting when both are available.
        if($wanted -and $have -and $have -ge $wanted){
            return [pscustomobject]@{
                Satisfied=$true
                Reason="Installed matching driver '$($d.DeviceName)' version $($d.DriverVersion) is >= package version $($Package.Version)"
                Device=$d.DeviceName
            }
        }

        if($releaseDate -and $haveDate -and $haveDate -ge $releaseDate){
            return [pscustomobject]@{
                Satisfied=$true
                Reason="Installed matching driver '$($d.DeviceName)' dated $($haveDate.ToString('yyyy-MM-dd')) is >= package release date $($releaseDate.ToString('yyyy-MM-dd'))"
                Device=$d.DeviceName
            }
        }

        # If ASUS and Windows expose the same version text, treat that as an exact
        # installed match even when the release date metadata is absent.
        if($wanted -and $have -and ([string]$d.DriverVersion).Trim() -eq ([string]$Package.Version).Trim()){
            return [pscustomobject]@{
                Satisfied=$true
                Reason="Installed matching driver '$($d.DeviceName)' has the exact package driver version $($d.DriverVersion); installer suppressed."
                Device=$d.DeviceName
            }
        }
    }

    return [pscustomobject]@{Satisfied=$false;Reason='No matching installed driver at or above the ASUS package version/date was found';Device=''}
}

function Test-InstalledComponentSatisfiesAsusPackage {
    param(
        [Parameter(Mandatory)]$Package,
        [Parameter(Mandatory)]$InstalledDrivers,
        [Parameter(Mandatory)]$InstalledSoftware
    )

    $title = [string]$Package.Title
    $InstalledDrivers = @($InstalledDrivers)
    $InstalledSoftware = @($InstalledSoftware)
    $isDriver = [bool](Test-PackageLooksLikeDriver -Package $Package)
    $wanted = Convert-ToComparableVersion ([string]$Package.Version)
    $releaseDate = $null
    try { if([string]$Package.ReleaseDate){ $releaseDate=[datetime]$Package.ReleaseDate } } catch {}

    if($isDriver){
        # v28: authoritative whole-driver reconciliation. This runs before family-only
        # checks so Intel platform packages (TXT, VPU, PMT, PPM, etc.) are recognized
        # from their actual installed PnP driver records even when the friendly name
        # differs from the ASUS catalog title.
        $universal=Test-InstalledDriverMatchesAsusPackage -Package $Package -InstalledDrivers $InstalledDrivers
        if($universal.Satisfied){ return $universal }

        $family = Get-PackageComponentFamily -Package $Package

        # v84 Intel Chipset INF anti-repeat gate:
        # Intel's chipset setup is an INF-update bundle, not one conventional device
        # driver. The device-family matcher intentionally does not classify every
        # Intel system device as a single family, so inspect chipset-specific records
        # and the installed Intel Chipset Device Software product explicitly.
        if($family -eq 'Chipset' -and $title -match '(?i)Intel.*Chipset.*Software'){
            $chipsetSoftwareMatches=@($InstalledSoftware | Where-Object {
                ([string]$_.DisplayName -match '(?i)Intel.*Chipset.*(Device )?Software') -and
                ([string]$_.Publisher -match '(?i)Intel')
            })
            foreach($csw in $chipsetSoftwareMatches){
                $haveSoftware=Convert-ToComparableVersion ([string]$csw.DisplayVersion)
                if($wanted -and $haveSoftware -and $haveSoftware -ge $wanted){
                    return [pscustomobject]@{
                        Satisfied=$true
                        Reason="Installed Intel chipset software '$($csw.DisplayName)' version $($csw.DisplayVersion) is >= ASUS package $($Package.Version); chipset installer suppressed."
                        Device=$csw.DisplayName
                    }
                }
            }

            $chipsetDevicePattern='(?i)(SMBus|LPC Controller|Host Bridge|PCI Express Root Port|GPIO|SPI Controller|PMC|PCH|System device|Chipset|I2C Controller|Thermal subsystem)'
            $excludeChipsetPattern='(?i)(Innovation Platform Framework|\bIPF\b|VPU|AI Boost|Neural|NPU|Graphics|Display|Management Engine|\bMEI\b|Serial IO|Dynamic Tuning|Smart Sound|\bSST\b|\bGNA\b|Gaussian|Rapid Storage|\bRST\b|\bVMD\b)'
            $chipsetRecords=@($InstalledDrivers | Where-Object {
                $recordText="$($_.DeviceName) $($_.Manufacturer) $($_.DeviceID) $($_.HardwareID) $($_.DeviceClass)"
                ($recordText -match '(?i)Intel|VEN_8086') -and
                ($recordText -match $chipsetDevicePattern) -and
                ($recordText -notmatch $excludeChipsetPattern)
            })
            if($chipsetRecords.Count -gt 0){
                $comparableChipsetVersions=@()
                $unknownChipsetVersion=$false
                foreach($cr in $chipsetRecords){
                    $haveChipset=Convert-ToComparableVersion ([string]$cr.DriverVersion)
                    if($haveChipset){
                        $comparableChipsetVersions+=@([pscustomobject]@{Record=$cr;Version=$haveChipset})
                    } else {
                        $unknownChipsetVersion=$true
                    }
                }
                $newerOrSame=@($comparableChipsetVersions | Where-Object {$wanted -and $_.Version -ge $wanted})
                if($newerOrSame.Count -gt 0){
                    $hit=$newerOrSame[0]
                    return [pscustomobject]@{
                        Satisfied=$true
                        Reason="Installed Intel chipset/system-device driver '$($hit.Record.DeviceName)' version $($hit.Record.DriverVersion) is >= ASUS chipset bundle version $($Package.Version); installer suppressed to prevent same-version/downgrade overwrite."
                        Device=$hit.Record.DeviceName
                    }
                }
                if($unknownChipsetVersion){
                    return [pscustomobject]@{
                        Satisfied=$true
                        Reason="Intel chipset/system-device records are present but at least one matching record has no comparable driver version; fail-closed anti-downgrade policy suppresses the chipset bundle rather than risk overwriting an unknown same/newer component."
                        Device=([string]$chipsetRecords[0].DeviceName)
                    }
                }
            }
        }

        # v84 VPU hotfix: independently inspect live Intel AI Boost/NPU PnP properties.
        # If Windows says the device is present and OK but does not expose a comparable
        # driver version, fail closed instead of launching the ASUS EXE blindly.
        if($family -eq 'Intel VPU'){
            $vpuDevices=@(Get-IntelVpuPnpDriverState)
            foreach($vpu in $vpuDevices){
                $haveVpu=Convert-ToComparableVersion ([string]$vpu.DriverVersion)
                if($wanted -and $haveVpu -and $haveVpu -ge $wanted){
                    return [pscustomobject]@{
                        Satisfied=$true
                        Reason="Live PnP properties show Intel VPU device '$($vpu.DeviceName)' already has driver version $($vpu.DriverVersion), >= ASUS package $($Package.Version); installer suppressed."
                        Device=$vpu.DeviceName
                    }
                }
                if(-not $haveVpu -and ([string]$vpu.Status -eq 'OK')){
                    return [pscustomobject]@{
                        Satisfied=$true
                        Reason="Live Intel VPU device '$($vpu.DeviceName)' is present and reports Status=OK, but Windows did not expose a comparable driver version; fail-closed anti-downgrade protection suppresses the installer."
                        Device=$vpu.DeviceName
                    }
                }
            }
        }
        foreach($d in @($InstalledDrivers)){
            $dev = [pscustomobject]@{
                Name = [string]$d.DeviceName
                Manufacturer = [string]$d.Manufacturer
                PNPDeviceID = [string]$d.DeviceID
                HardwareID = [string]$d.HardwareID
            }
            $df = Get-DeviceComponentFamily -Device $dev
            if(-not $family -or -not $df -or $df -ne $family){ continue }

            # Downgrade protection: when a matching driver family is already present but
            # the vendor catalog exposes no parseable target version/date, do not guess.
            # The installer is retained in the archive, but execution is blocked because
            # the script cannot prove that the candidate is newer than the installed driver.
            if(-not $wanted -and -not $releaseDate){
                return [pscustomobject]@{
                    Satisfied=$true
                    Reason="Matching installed $family driver '$($d.DeviceName)' is present, but the candidate has no comparable version/release date; fail-closed downgrade protection blocks an unverified overwrite"
                    Device=$d.DeviceName
                }
            }

            $have = Convert-ToComparableVersion ([string]$d.DriverVersion)
            if($wanted -and $have -and $have -ge $wanted){
                return [pscustomobject]@{
                    Satisfied=$true
                    Reason="Installed $family driver $($d.DriverVersion) on '$($d.DeviceName)' >= ASUS package $($Package.Version)"
                    Device=$d.DeviceName
                }
            }

            $haveDate=$null
            try { if([string]$d.DriverDate){$haveDate=[datetime]$d.DriverDate} } catch {}
            if($releaseDate -and $haveDate -and $haveDate -ge $releaseDate){
                return [pscustomobject]@{
                    Satisfied=$true
                    Reason="Installed $family driver '$($d.DeviceName)' dated $($haveDate.ToString('yyyy-MM-dd')) is not older than ASUS package release $($releaseDate.ToString('yyyy-MM-dd'))"
                    Device=$d.DeviceName
                }
            }
        }
    }
    else {
        # Generic software reconciliation. This deliberately covers ASUS utilities
        # such as Smart Display Control that were previously absent from the small
        # hard-coded software-name list.
        $title = [string]$Package.Title
        $tokens = @(
            $title -replace '(?i)\b(ASUS|ROG|Driver|Drivers|Software|Package|Utility|Utilities|V\d+(?:\.\d+)*)\b',' ' `
            -replace '[^A-Za-z0-9]+',' '
        ) -split '\s+' | Where-Object { $_.Length -ge 4 } | Select-Object -Unique

        foreach($sw in @($InstalledSoftware)){
            $name = [string]$sw.DisplayName
            if(-not $name){ continue }
            $hits = 0
            foreach($token in $tokens){
                if($name -match [regex]::Escape($token)){ $hits++ }
            }
            if($hits -lt 2 -and $tokens.Count -gt 1){ continue }

            $have = Convert-ToComparableVersion ([string]$sw.DisplayVersion)
            if(-not $wanted -or ($have -and $have -ge $wanted)){
                return [pscustomobject]@{
                    Satisfied=$true
                    Reason="Installed software '$name' $($sw.DisplayVersion) satisfies ASUS package $($Package.Title) $($Package.Version)"
                    Device=$name
                }
            }
        }
    }

    return [pscustomobject]@{Satisfied=$false;Reason='No installed component at or above the selected package version was found';Device=''}
}


function Test-NonBlockingAsusPackage {
    param([Parameter(Mandatory=$true)]$Package)
    $title=[string]$Package.Title
    # ASUS describes displayHDR as a certificate helper that exposes an HDR
    # certificate in Settings/Display when the panel is certified. It is not a
    # device driver and its CMD helper can return 1 when there is no applicable
    # certificate action. Treat only exit code 1 for this exact package as
    # non-blocking; real driver/setup failures remain blocking.
    if($title -match '^(?i:displayHDR)$'){return $true}
    return $false
}


function Test-StoreCompanionInstalled {
    param([Parameter(Mandatory)]$App)
    $fake=[pscustomobject]@{Title=[string]$App.Name;Category='Microsoft Store Application';DownloadUrl="https://apps.microsoft.com/detail/$($App.Id)"}
    try { return [bool](Test-StoreAppInstalled -Package $fake) } catch { return $false }
}

function Reset-WingetMicrosoftStoreSource {
    param([Parameter(Mandatory)][string]$WingetPath)
    try {
        Write-Log 'WinGet Microsoft Store source reset requested after a Store transaction returned success without a verifiable AppX installation.' 'WARN'
        $p=Start-Process -FilePath $WingetPath -ArgumentList @('source','reset','--force','--disable-interactivity') -Wait -PassThru -NoNewWindow -ErrorAction Stop
        Write-Log "WinGet source reset exit code: $($p.ExitCode)." $(if($p.ExitCode -eq 0){'OK'}else{'WARN'})
        return ($p.ExitCode -eq 0)
    } catch {
        Write-Log "WinGet Microsoft Store source reset failed: $($_.Exception.Message)" 'WARN'
        return $false
    }
}

function Install-RelatedMicrosoftStoreApps {
    param(
        [Parameter(Mandatory=$true)]$Devices,
        [Parameter(Mandatory=$true)]$AsusPackages
    )
    Write-Log 'STAGE 07G - Best-effort Microsoft Store hardware/driver companion reconciliation (non-interactive; non-blocking)' 'STEP'
    Write-Log 'Store policy: Store applications are optional companions, never driver prerequisites. The installer does not open Store pages or launch companion GUIs. Each missing app receives at most one silent, time-bounded WinGet attempt; absent/unverified apps are recorded as optional and do not stop package, OEM utility or resume processing.' 'INFO'
    $apps=@(
        [pscustomobject]@{Name='Intel Graphics Software';Id='9P8K5G2MWW6Z';Publisher='Intel';Patterns='Intel.*(Graphics|Display|Arc)|VEN_8086|9P8K5G2MWW6Z'},
        [pscustomobject]@{Name='Intel Graphics Command Center';Id='9PLFNLNT3G5G';Publisher='Intel';Patterns='Intel.*(Graphics|Display|Arc)|VEN_8086|9PLFNLNT3G5G'},
        [pscustomobject]@{Name='Realtek Audio Control';Id='9P2B8MCSVPLN';Publisher='Realtek Semiconductor Corp.';Patterns='Realtek.*Audio|Realtek.*Codec|HDAUDIO|VEN_10EC|9P2B8MCSVPLN'},
        [pscustomobject]@{Name='NVIDIA Control Panel';Id='9NF8H0H7WMLT';Publisher='NVIDIA Corp.';Patterns='NVIDIA.*(Graphics|Display|Control.*Panel)|NVIDIAControlPanel|NVIDIACorp\.NVIDIAControlPanel|VEN_10DE|9NF8H0H7WMLT'},
        [pscustomobject]@{Name='Dolby Access';Id='9N0866FS04W8';Publisher='Dolby Laboratories';Patterns='Dolby|9N0866FS04W8'},
        [pscustomobject]@{Name='Armoury Crate';Id='9PM9DFQRDH3F';Publisher='ASUS';Patterns='Armoury Crate|ArmouryCrate|9PM9DFQRDH3F'},
        [pscustomobject]@{Name='Aura Creator';Id='9MWZ3VLW5HBW';Publisher='ASUS';Patterns='Aura Creator|Aura|Lighting|RGB|9MWZ3VLW5HBW'}
    )
    $hardwareText=''; try{$hardwareText=(@($Devices|ForEach-Object{"$($_.Name) $($_.Manufacturer) $($_.PNPDeviceID) $($_.HardwareID)"}) -join ' ')}catch{}
    $catalogText=''; try{$catalogText=(@($AsusPackages|ForEach-Object{"$($_.Title) $($_.Category) $($_.DownloadUrl)"}) -join ' ')}catch{}
    $allText="$hardwareText $catalogText"
    $applicable=@()
    foreach($app in $apps){
        $match=($allText -match [string]$app.Patterns)
        if($app.Publisher -eq 'ASUS' -and $script:OemBrand -ne 'ASUS'){$match=$false}
        if($match){$applicable+= $app}else{Write-Log "[MSSTORE] Skipping unrelated Store companion '$($app.Name)' because no matching hardware/catalog relationship was found." 'INFO'}
    }
    if($applicable.Count -eq 0){Write-Log 'No related Store companion applications were selected for this hardware baseline.' 'INFO';return [pscustomobject]@{Attempted=0;Installed=0;Deferred=0;BlockingDeferred=0}}
    $winget=Get-Command winget.exe -ErrorAction SilentlyContinue
    if($script:UPnPDevicesInstall){
        $attempted=0;$installed=0;$deferred=0
        foreach($app in $applicable){
            if([string]$app.Name -eq 'Dolby Access'){Write-Log '[MSSTORE] Dolby Access is excluded from device-only mode.' 'INFO';continue}
            $folderName=([string]$app.Name -replace '[\\/:*?"<>|]','_')
            $cacheDirectory=Join-Path (Join-Path $DownloadRoot '04 Device-Associated Store Utilities') $folderName
            $fake=[pscustomobject]@{Title=[string]$app.Name;Category='Microsoft Store Application';DownloadUrl="https://apps.microsoft.com/detail/$($app.Id)"}
            if(Test-StoreAppInstalled -Package $fake){$installed++;Write-Log "[MSSTORE] $($app.Name) is already installed; no Store operation is needed." 'OK';continue}
            if($script:DownloadAllContentMode){
                if($winget){
                    $attempted++
                    $cache=Save-StorePackageToOfflineCache -WingetPath $winget.Source -PackageId ([string]$app.Id) -CacheDirectory $cacheDirectory -Label ([string]$app.Name) -NamePattern ([string]$app.Patterns)
                    if(-not $cache -or -not $cache.Succeeded){$deferred++;Write-Log "[MSSTORE] $($app.Name) did not yield an offline AppX/MSIX payload; it will be skipped without an online install transaction." 'INFO'}
                }else{$deferred++;Write-Log "[MSSTORE] WinGet is unavailable; no offline payload was staged for $($app.Name)." 'INFO'}
                continue
            }
            if(Install-DownloadedStorePayload -Directory $cacheDirectory -NamePattern ([string]$app.Patterns)){$installed++;Write-Log "[MSSTORE] $($app.Name) was installed from its archived local payload." 'OK'}
            else{$deferred++;Write-Log "[MSSTORE] No usable local AppX/MSIX payload is available for $($app.Name); the online Store install transaction is excluded from device-only mode." 'INFO'}
        }
        Write-Log "PnP-only offline Store companion pass complete: cached-attempts=$attempted, installed-or-present=$installed, skipped=$deferred. No Store install transaction was started." 'INFO'
        return [pscustomobject]@{Attempted=$attempted;Installed=$installed;Deferred=$deferred;BlockingDeferred=0}
    }
    if(-not $winget){Write-Log 'WinGet is unavailable. Related Store companions are skipped as optional; continuing with drivers and OEM utilities.' 'WARN';return [pscustomobject]@{Attempted=0;Installed=0;Deferred=$applicable.Count;BlockingDeferred=0}}
    if(-not (Initialize-MicrosoftStoreForCurrentUser)){Write-Log 'Microsoft Store is not ready for this user. Related Store companions are skipped as optional; continuing with drivers and OEM utilities.' 'WARN';return [pscustomobject]@{Attempted=0;Installed=0;Deferred=$applicable.Count;BlockingDeferred=0}}
    $attempted=0;$installed=0;$deferred=0
    foreach($app in $applicable){
        $fake=[pscustomobject]@{Title=[string]$app.Name;Category='Microsoft Store Application';DownloadUrl="https://apps.microsoft.com/detail/$($app.Id)"}
        $priorSkip=@()
        try{$priorSkip=@(Read-PackageResumeState | Where-Object { ([string]$_.InstallStatus -like 'SkippedOptionalStore*') -and (([string]$_.Title -match [regex]::Escape([string]$app.Name)) -or ([string]$_.DownloadUrl -match [regex]::Escape([string]$app.Id))) })}catch{}
        if($priorSkip.Count -gt 0){$deferred++;Write-Log "[MSSTORE] $($app.Name) was already recorded as an optional skipped Store companion in the package checkpoint. Not retrying it during this invocation or subsequent -Resume runs." 'INFO';continue}
        if(Test-StoreAppInstalled -Package $fake){$installed++;Write-Log "[MSSTORE] $($app.Name) is already registered in AppX. No download, Store page or GUI launch is needed." 'OK';continue}
        $attempted++
        try{
            Write-Log "[MSSTORE] One best-effort silent install of '$($app.Name)' using the official msstore source and Product ID $($app.Id); no UI launch." 'STEP'
            $wp=Invoke-WingetMsStoreInstall -WingetPath $winget.Source -PackageId $app.Id -Exact -Silent -TimeoutSeconds 90
            $code=[int]$wp.ExitCode;Start-Sleep -Seconds 3
            if(Test-StoreAppInstalled -Package $fake){$installed++;Write-Log "[MSSTORE] $($app.Name) is registered in AppX after WinGet exit code $code." 'OK'}
            else{$deferred++;Write-Log "[MSSTORE] WinGet returned $code for $($app.Name), but its AppX identity is not verifiable. Recording an optional deferred companion and continuing; this is not an installer failure." 'WARN'}
        }catch{$deferred++;Write-Log "[MSSTORE] Optional companion '$($app.Name)' could not be installed: $($_.Exception.Message). Continuing with the remaining workflow." 'WARN'}
    }
    Write-Log "Related Microsoft Store pass complete: attempted=$attempted, installed-or-present=$installed, optional-deferred=$deferred, blocking-deferred=0." 'OK'
    return [pscustomobject]@{Attempted=$attempted;Installed=$installed;Deferred=$deferred;BlockingDeferred=0}
}

function Invoke-PackageCompanionExecutables {
    param(
        [Parameter(Mandatory)][string]$ExtractDirectory,
        [Parameter(Mandatory)][string]$PrimaryPath,
        [string]$PackageTitle='Package'
    )
    if(-not (Test-Path -LiteralPath $ExtractDirectory)){ return 0 }
    $primary=[IO.Path]::GetFullPath($PrimaryPath)
    $companions=@(Get-ChildItem -LiteralPath $ExtractDirectory -Recurse -File -Filter '*.exe' -ErrorAction SilentlyContinue |
        Where-Object { ([IO.Path]::GetFullPath($_.FullName) -ine $primary) -and $_.Name -notmatch '(?i)(setup|install|installer|uninstall|update|firmware|flash|bios)' })
    if($companions.Count -gt 0){
        Write-Log "  COMPANION PASS: '$PackageTitle' contains $($companions.Count) optional executable(s). They remain in the extracted archive because no package-specific silent/no-restart install profile is configured; none will open a visible utility or wizard." 'INFO'
    }
    return 0
}


function Invoke-InteractiveStoreApp {
    param(
        [Parameter(Mandatory)][string]$DisplayName,
        [Parameter(Mandatory)][string]$NamePattern
    )
    # Retained for backward-compatible call sites only. Store companion GUIs are
    # configuration apps, not installation steps; launching them and waiting for
    # process exit caused the observed resume hang. Never open a Store app here.
    Write-Log "  [$DisplayName] GUI launch intentionally skipped. Store companion presence/installation is handled non-interactively; no Store UI or indefinite process wait is permitted." 'INFO'
    return $true
}

function Test-IsIntelGraphicsPackage {
    param([Parameter(Mandatory)]$Package)
    $t = "$(if($null -ne $Package.Category){$Package.Category}) $(if($null -ne $Package.Title){$Package.Title})"
    $url = [string]$Package.DownloadUrl
    $raw = ''
    try { $raw = [string]($Package.Raw | ConvertTo-Json -Depth 20 -Compress) } catch {}
    if($t -match '(?i)Command\s*Center|Graphics\\s*Command\s*Center|Intel\s*Graphics\s*Command' -or $url -match '(?i)9PLFNLNT3G5G') { return $false }
    return [bool](
        ($t -match '(?i)Intel.*(Graphic|Graphics|Display)') -or
        ($raw -match '(?i)ArrowLake.?HX|7D67|Intel.*Graphics.*Driver|Intel Graphic driver') -or
        ($url -match '(?i)Intel.*Graphics|Intel.*Display')
    )
}

function Invoke-IntelGraphicsCommandCenterGate {
    param([switch]$StopOnFailure)
    $displayName = 'Intel Graphics Command Center'
    $storeId = '9PLFNLNT3G5G'
    Write-Log "  INTEL GRAPHICS COMPANION CHECK: verify presence/version only; never open the app as an installation gate. Store version upgrades are a separate transaction." 'STEP'
    try {
        $gccPackage = [pscustomobject]@{Title=$displayName;Category='Microsoft Store Application';DownloadUrl="https://apps.microsoft.com/detail/$storeId"}

        # Existing installed package is sufficient for the dependency/presence gate.
        # Never launch IGCC merely to make the installer continue: its GUI can remain
        # open indefinitely and does not install or update the graphics driver.
        $appxMatches = @()
        try {
            $appxMatches = @(Get-AppxPackage -ErrorAction SilentlyContinue | Where-Object {
                ([string]$_.Name -match '(?i)IntelGraphicsExperience|AppUp\.IntelGraphicsExperience') -or
                ([string]$_.PackageFamilyName -match '(?i)IntelGraphicsExperience|AppUp\.IntelGraphicsExperience')
            })
        } catch {}

        $storeInstalled = $false
        try { $storeInstalled = [bool](Test-StoreAppInstalled -Package $gccPackage) } catch {}

        if($appxMatches.Count -gt 0 -or $storeInstalled){
            $detectedVersions = @($appxMatches | ForEach-Object { [string]$_.Version } | Where-Object { $_ })
            if($detectedVersions.Count -gt 0){
                Write-Log "  [$displayName] Already installed (AppX version(s): $($detectedVersions -join ', ')); not launching the GUI. Companion presence gate satisfied." 'OK'
            } else {
                Write-Log "  [$displayName] Already installed; installed version is not exposed by the current detection path. Not launching the GUI; companion presence gate satisfied." 'OK'
            }
            return $true
        }

        if($script:UPnPDevicesInstall){
            $cacheDirectory=Join-Path (Join-Path $DownloadRoot '04 Device-Associated Store Utilities') 'Intel Graphics Command Center'
            if(Install-DownloadedStorePayload -Directory $cacheDirectory -NamePattern '(?i)IntelGraphicsExperience|AppUp\.IntelGraphicsExperience|9PLFNLNT3G5G'){Write-Log "  [$displayName] Installed from the local offline Store payload; no network transaction was used." 'OK';return $true}
            Write-Log "  [$displayName] No installed copy or usable offline package was found. The online Store install transaction is excluded; continuing without this optional companion." 'INFO';return $true
        }

        $winget = Get-Command winget.exe -ErrorAction SilentlyContinue
        if(-not $winget){
            Write-Log "  [$displayName] Not installed and WinGet is unavailable; cannot install the required Store companion." 'ERROR'
            return $false
        }
        if(-not (Initialize-MicrosoftStoreForCurrentUser)){
            Write-Log "  [$displayName] Not installed and Microsoft Store is not ready for the current user." 'ERROR'
            return $false
        }

        Write-Log "  [$displayName] Not installed; installing from Microsoft Store. The app will not be launched after installation." 'STEP'
        $gccResult = Invoke-WingetMsStoreInstall -WingetPath $winget.Source -PackageId $storeId -Exact -Silent -TimeoutSeconds 180
        $gccCode = [int]$gccResult.ExitCode
        if($gccCode -notin @(0,3010)){
            Write-Log "  [$displayName] Microsoft Store installation returned exit code $gccCode." 'ERROR'
            return $false
        }

        $verified = $false
        try {
            $verifyAppx = @(Get-AppxPackage -ErrorAction SilentlyContinue | Where-Object {
                ([string]$_.Name -match '(?i)IntelGraphicsExperience|AppUp\.IntelGraphicsExperience') -or
                ([string]$_.PackageFamilyName -match '(?i)IntelGraphicsExperience|AppUp\.IntelGraphicsExperience')
            })
            $verified = $verifyAppx.Count -gt 0
        } catch {}
        if(-not $verified){
            try { $verified = [bool](Test-StoreAppInstalled -Package $gccPackage) } catch {}
        }
        if(-not $verified){
            Write-Log "  [$displayName] Store installer returned exit code $gccCode, but post-install presence verification failed." 'ERROR'
            return $false
        }

        Write-Log "  [$displayName] Installed and verified; GUI launch skipped. Companion presence gate satisfied." 'OK'
        return $true
    } catch {
        Write-Log "  [$displayName] Companion presence check failed: $($_.Exception.Message)" 'ERROR'
        return $false
    }
}

function Get-InfPublishedDriverVersion {
    param([Parameter(Mandatory)][string]$InfPath)
    try{
        $content=Get-Content -LiteralPath $InfPath -Raw -ErrorAction Stop
        $match=[regex]::Match($content,'(?im)^\s*DriverVer\s*=\s*[^,\r\n]*,\s*(\d+(?:\.\d+){1,3})\s*(?:;.*)?$')
        if($match.Success){return Convert-ToComparableVersion $match.Groups[1].Value}
    }catch{}
    return $null
}

function Install-AsusMatchedInfPackage {
    param(
        [Parameter(Mandatory)][string]$ExtractDirectory,
        [Parameter(Mandatory)][string]$ArchivePath,
        [Parameter(Mandatory)]$Package,
        [Parameter(Mandatory)]$Devices,
        [Parameter(Mandatory)]$InstalledDrivers
    )
    $infs=@(Get-ChildItem -LiteralPath $ExtractDirectory -Recurse -Filter '*.inf' -File -ErrorAction SilentlyContinue|Sort-Object FullName)
    if($infs.Count -eq 0){return [pscustomobject]@{Installed=0;Skipped=0;RebootRequired=$false;Reason='No INF files found'}}
    $installed=0;$skipped=0
    $pnputil=Join-Path $env:SystemRoot 'System32\pnputil.exe'
    foreach($inf in $infs){
        if($script:PnPInstallBatchRebootRequired){break}
        $matchedDevices=@($Devices|Where-Object{Test-InfSupportsLiveDevice -InfPath $inf.FullName -Device $_})
        if($matchedDevices.Count -eq 0){continue}
        if(Test-PnPInstallCheckpointCompleted -Path $inf.FullName){Write-Log "[$($Package.Title)] INF '$($inf.Name)' is already recorded as installed in the ProgramData checkpoint; suppressing duplicate pnputil execution." 'OK';$installed++;continue}
        $candidateVersion=Get-InfPublishedDriverVersion -InfPath $inf.FullName
        if(-not $candidateVersion){Write-Log "[$($Package.Title)] INF '$($inf.Name)' matches live hardware, but has no readable DriverVer; skipping to avoid replacing an unverified/newer driver." 'WARN';$skipped++;continue}
        $newerOrEqualInstalled=$false
        foreach($device in $matchedDevices){
            $targetIds=@(Get-DeviceHardwareIds -Device $device|ForEach-Object{([string]$_).ToUpperInvariant()})
            foreach($driver in @($InstalledDrivers)){
                $driverIds=@([string]$driver.DeviceID,[string]$driver.HardwareID)
                $idMatch=$false
                foreach($id in $driverIds){if($id -and ($targetIds -contains $id.ToUpperInvariant())){$idMatch=$true;break}}
                if(-not $idMatch){continue}
                $installedVersion=Convert-ToComparableVersion ([string]$driver.DriverVersion)
                if($installedVersion -and ($installedVersion -gt $candidateVersion -or ($installedVersion -eq $candidateVersion -and -not $script:ForceOfflineInstall))){$newerOrEqualInstalled=$true;Write-Log "[$($Package.Title)] INF '$($inf.Name)' version $candidateVersion skipped for '$($device.Name)': installed driver $installedVersion is newer, or equal without -Force." 'OK';break}
            }
            if($newerOrEqualInstalled){break}
        }
        if($newerOrEqualInstalled){$skipped++;continue}
        Set-PnPInstallCheckpointCurrent -Status 'InstallingDriverINF' -Label ([string]$Package.Title) -Path $inf.FullName -SourceArchivePath $ArchivePath -Version ([string]$candidateVersion)
        try{
            $process=Start-Process -FilePath $pnputil -ArgumentList @('/add-driver',('"{0}"' -f $inf.FullName),'/install') -Wait -PassThru -NoNewWindow -ErrorAction Stop
            Write-Log "[$($Package.Title)] pnputil installed matched INF '$($inf.Name)' (DriverVer=$candidateVersion), exit $($process.ExitCode)." $(if($process.ExitCode -eq 0){'OK'}else{'WARN'})
            if($process.ExitCode -eq 0){
                $installed++
                $checkpointResult=Register-PnPInstallCompletion -Label ("{0} INF {1}" -f $Package.Title,$inf.Name) -Path $inf.FullName -SourceArchivePath $ArchivePath -Version ([string]$candidateVersion) -ExitCode 0
                if($checkpointResult.BatchRebootRequired){[void](Invoke-PnPBatchRestart)}
            }else{$skipped++}
        }catch{Write-Log "[$($Package.Title)] pnputil failed for matched INF '$($inf.Name)': $($_.Exception.Message)" 'WARN';$skipped++}
    }
    return [pscustomobject]@{Installed=$installed;Skipped=$skipped;RebootRequired=[bool]$script:PnPInstallBatchRebootRequired;Reason=if($installed -gt 0){'Matched INF files installed using pnputil'}else{'No safe newer matched INF install was available'}}
}

function Install-AsusFullPackages {
    param(
        [Parameter(Mandatory)]$Devices,
        # v66: use a distinct parameter name so it cannot collide with the local
        # $packages working variable under PowerShell's case-insensitive rules.
        [Parameter(Mandatory)]$CatalogPackages,
        [Parameter(Mandatory)]$InstalledDrivers,
        [Parameter(Mandatory)]$InstalledSoftware
    )
    $script:CurrentLiveDevices=@($Devices)
    Write-Log 'STAGE 07B - ASUS package workflow: global archive/download gate -> serial approved unattended installs -> saved checkpoint -> next package' 'STEP'
    Write-Log 'v74 parser-safe XTU detection: catalog input uses CatalogPackages and dependency sorting uses InputPackages; no case-insensitive Packages/packages parameter collision is possible.' 'INFO'
    # IMPORTANT: PowerShell variable names are case-insensitive. In v64, the
    # parameter $Packages and local $packages were therefore the SAME variable.
    # The assignment below effectively assigned the parameter to itself; when the
    # catalog array was empty/null at binding time, the mandatory object[] parameter
    # of Sort-PackagesForDependencyOrder received $null and terminated the run.
    # Keep the input parameter name distinct from the local working list.
    $packageList=@($CatalogPackages)
    if($packageList.Count -eq 0){Write-Log 'No ASUS full setup packages were available from the official catalog. The catalog request may have failed due to temporary DNS/network availability; the persistent resume checkpoint remains unchanged.' 'WARN';return [pscustomobject]@{Installed=0;Downloaded=0;RebootRequired=$false;StoppedForInstallerFailure=$false}}
    # v66: $packages is now a local working variable, not an alias for a parameter.
    $packages=@($packageList)
    Write-Log "ASUS package working list created: $($packages.Count) object(s)." 'INFO'
    $legacyInstalledTitles=@(Get-LegacyInstalledAsusTitles)
    if($legacyInstalledTitles.Count -gt 0){Write-Log "Resume migration: found $($legacyInstalledTitles.Count) ASUS package(s) previously completed by v10; those packages will be marked installed and skipped." 'OK'}

    # Dependency-aware serial order: ALL device-driver packages are processed before
    # companion applications/utilities. Within the driver phase the Intel graphics
    # driver is first, followed by Intel platform prerequisites, then other drivers.
    # Companion software such as Intel Graphics Command Center is deliberately placed
    # after the driver phase and is individually gated against its live driver prerequisite.
    if($packages.Count -gt 0){
        $packages=@(Sort-PackagesForDependencyOrder -InputPackages @($packages))
    } else {
        Write-Log 'ASUS dependency sort skipped because the package list is empty.' 'WARN'
    }
    Write-Log "Dependency sort completed successfully: $($packages.Count) package object(s) returned." 'OK'
    Write-Log 'Dependency order: driver packages first (Intel Graphics -> Intel IPF -> Intel platform -> remaining drivers), followed by companion software/utilities. A companion package cannot run until its required device driver is detected as installed.' 'INFO'
    $ipfCandidates=@($packages | Where-Object { "$($_.Category) $($_.Title)" -match '(?i)Innovation Platform Framework|\bIPF\b' })
    if($ipfCandidates.Count -gt 0){Write-Log "Intel Innovation Platform Framework is an explicit ASUS package target: $($ipfCandidates.Count) catalog candidate(s) retained; the highest-priority x64 candidate will be processed before other Intel platform prerequisites and before Intel XTU." 'OK'}
    else{Write-Log 'The primary ASUS catalog has no IPF candidate; the dedicated compatible-ASUS IPF checkpoint runs before XTU.' 'INFO'}

    # Get-AsusOfficialPackages has already applied latest-version selection separately
    # to driver and non-driver logical targets. Preserve that selected list unchanged here;
    # hardware applicability remains an install gate, not a reason to fabricate/replace OEM packages.
    Write-Log 'Latest-only ASUS driver and software selection was completed during catalog discovery; the package phase consumes that selected list without a second version-selection pass.' 'OK'

    Write-Log 'STAGE 07B-RECONCILE: starting non-fatal installed-state reconciliation report.' 'STEP'
    try {
        Export-ResumeReconciliation -Packages @($packages) -InstalledDrivers @($InstalledDrivers) -InstalledSoftware @($InstalledSoftware)
    } catch {
        Write-Log ("STAGE 07B-RECONCILE: report generation failed but installer will continue. {0}" -f $_.Exception.Message) 'WARN'
    }
    Write-Log 'STAGE 07B-RECONCILE: completed; entering package installation loop.' 'OK'

    $asusDir=Join-Path $DownloadRoot '01 ASUS G635LW Official Packages';New-Item -ItemType Directory -Force -Path $asusDir|Out-Null
    $resumeRows=@(Read-PackageResumeState)
    $installLedger=@(Read-PackageInstallLedger)
    $currentRunFingerprints=@{}
    $installed=0;$downloaded=0;$reboot=$false;$stopped=$false;$deferredReboot=$false;$deferredStore=$false;$index=0
    Write-Log "Anti-repeat persistent ledger contains $($installLedger.Count) historical package fingerprint(s); the current run also maintains an in-memory duplicate-launch guard." 'INFO'
    $batchState=Get-AsusPackageBatchState
    Write-Log 'v94.8 UNATTENDED POLICY: recognized installer modes suppress UI and restart requests. No automatic Windows restart is initiated; a vendor restart requirement is recorded and deferred while the serial install sequence continues.' 'STEP'
    Write-Log 'GLOBAL DOWNLOAD GATE: every selected archive in this phase is downloaded and verified before serial installation begins. Only after ALL-CONTENT-DOWNLOAD-COMPLETE.json exists does the installer loop run; files are consumed in dependency order and recorded in persistent resume/ledger state.' 'STEP'

    foreach($pkg in $packages){
        if($script:UnattendedRestartViolation){Write-Log "[$($pkg.Title)] Remaining ASUS package processing stopped because an earlier installer reported a restart-suppression violation." 'ERROR';$stopped=$true;break}
        $index++
        $oneTimeText="$($pkg.Category) $($pkg.Title) $($pkg.Description) $($pkg.DownloadUrl)"
        $appCacheAlreadyInstalled=Test-OneTimeAppCacheInstalled -Text $oneTimeText
        if($appCacheAlreadyInstalled -and -not $script:OverwriteExisting -and -not $script:ForceOfflineInstall){
            $cachedRecord=Get-OneTimeAppCacheRecord -Text $oneTimeText
            $allowNewerPnPPackage=$false
            if($script:UPnPDevicesInstall -and $cachedRecord){
                $cachedVersion=Convert-ToComparableVersion ([string]$cachedRecord.Version)
                $candidateVersion=Convert-ToComparableVersion ([string]$pkg.Version)
                $allowNewerPnPPackage=($cachedVersion -and $candidateVersion -and $candidateVersion -gt $cachedVersion)
            }
            if(-not $allowNewerPnPPackage){Write-Log "[$($pkg.Title)] AppCache confirms this package/version was already installed; preserving the archived copy and skipping replay." 'OK';continue}
            Write-Log "[$($pkg.Title)] Catalog version $($pkg.Version) is newer than the installed AppCache record $($cachedRecord.Version); the live installed-version gate will decide whether to launch it." 'INFO'
        }
        $key=Get-PackageKey -Package $pkg
        $dest=Get-PackageDestination -Package $pkg -AsusDirectory $asusDir
        $extractLeaf=(Get-SafePackageName -Package $pkg)+'-Extracted'
        if($script:UPnPDevicesInstall){$extractLeaf=('{0}-v{1}-{2}-Extracted' -f (Get-SafePackageName -Package $pkg),([string]$pkg.Version -replace '[^A-Za-z0-9._-]','_'),$key.Substring(0,8))}
        $extract=Join-Path $asusDir $extractLeaf
        $existing=Find-ExistingAsusPackage -Package $pkg -AsusDirectory $asusDir -PreferredPath $dest
        if($existing){$dest=$existing}
        $pkg.LocalPath=$dest

        $row=@($resumeRows|Where-Object{$_.PackageKey -eq $key})|Select-Object -First 1
        if($null -ne $row){ $row=Normalize-PackageResumeRow -Row $row }
        if(-not$row){
            $legacyHit=($legacyInstalledTitles -contains [string]$pkg.Title)
            $row=[pscustomobject]@{PackageKey=$key;Title=[string]$pkg.Title;Version=[string]$pkg.Version;DownloadUrl=[string]$pkg.DownloadUrl;LocalPath=$dest;DownloadStatus=if($legacyHit){'Downloaded'}else{'Pending'};InstallStatus=if($legacyHit){'Installed(Legacy)'}else{'Pending'};LastAction=if($legacyHit){'Imported from v10 completion evidence'}else{''};Updated=(Get-Date).ToString('o')}
        } else {
            $row=Normalize-PackageResumeRow -Row $row
            $row.LocalPath=$dest
        }
        # Force-reconciliation resume rule: a package completed by this force-reconciliation
        # run is not replayed after reboot. Historical Installed/Detected/Ledger rows are
        # deliberately NOT trusted as proof that this run reconciled the package.
        if($script:ForceReconcile -and -not $script:OverwriteExisting -and [string]$row.InstallStatus -match '^Installed\(ForceReconciled'){
            Write-Log "FORCE RECONCILIATION RESUME: '$($pkg.Title)' was successfully installed by this run; preserving its completion checkpoint." 'OK'
            continue
        }
        # Optional Store companions that already failed one bounded attempt are not retried
        # on every -Resume invocation. They remain documented in the resume file, but do not
        # hold the driver/OEM workflow hostage to Store registration or licensing.
        if([string]$row.InstallStatus -match '^SkippedOptionalStore'){
            Write-Log "[MSSTORE] '$($pkg.Title)' was previously recorded as an optional Store companion; skipping repeat Store attempts and continuing the package sequence." 'INFO'
            continue
        }
        $hardwareApplicable=$true
        if(Test-PackageLooksLikeDriver -Package $pkg){
            $assoc=Test-DriverPackageHardwareAssociation -Package $pkg -Devices $Devices -InstalledDrivers $InstalledDrivers
            $hardwareApplicable=[bool]$assoc.Applicable
            if((Get-PackageComponentFamily -Package $pkg) -eq 'NVIDIA Graphics' -and @($Devices | Where-Object { (Get-DeviceComponentFamily -Device $_) -eq 'NVIDIA Graphics' }).Count -gt 0){
                $hardwareApplicable=$true
                Write-Log '  ASUS-ONLY NVIDIA GATE: NVIDIA hardware is present; this ASUS catalog NVIDIA package remains eligible regardless of incomplete catalog metadata.' 'INFO'
            }
            Write-Log "  DRIVER ASSOCIATION: Family='$($assoc.Family)' | Applicable=$($assoc.Applicable) | $($assoc.Reason)" 'INFO'
        }
        # v41: hardware association is an INSTALL gate, never a DOWNLOAD gate. Every
        # official ASUS catalog package is archived first so the complete 57-entry
        # bundle is available even when a package targets an alternate hardware variant.

        # SECOND HARD GATE: reconcile the actual installed component immediately before
        # any download/installer launch. This catches packages that became installed
        # between the initial inventory and this package boundary.
        $packageFamily=Get-PackageComponentFamily -Package $pkg
        $isNvidiaAsusDriver=($packageFamily -eq 'NVIDIA Graphics' -and @($Devices | Where-Object { (Get-DeviceComponentFamily -Device $_) -eq 'NVIDIA Graphics' }).Count -gt 0)
        $resumeAlreadyInstalled=($row.InstallStatus -match '^Installed(?:\(|$)')
        # v94 force-reconciliation retains the one authoritative STAGE 06 snapshot.
        # Do not perform package-boundary inventory refreshes or let live version/date
        # comparisons suppress the official hardware-matched package installation.
        $gateDrivers=@($InstalledDrivers)
        $gateSoftware=@($InstalledSoftware)
        $installedGate=Test-AsusPackageAlreadySatisfied -Package $pkg -InstalledDrivers $gateDrivers -InstalledSoftware $gateSoftware
        if($isNvidiaAsusDriver -and $resumeAlreadyInstalled -and -not $script:ForceOfflineInstall){
            $installedGate=[pscustomobject]@{Satisfied=$true;Reason='This ASUS NVIDIA graphics package was already completed by the persistent ASUS installer ledger.'}
        } elseif($script:ForceReconcile -and $isNvidiaAsusDriver -and $installedGate.Satisfied){
            $installedGate=[pscustomobject]@{Satisfied=$false;Reason='Existing NVIDIA display driver is not accepted as proof of ASUS package provenance; the ASUS G635LW package must be installed.'}
            Write-Log '  ASUS-ONLY NVIDIA GATE: existing NVIDIA display driver will NOT satisfy this ASUS package. The official ASUS G635LW package will be installed.' 'WARN'
        }
        $forceReplayInstalledGate=$false
        if($script:ForceOfflineInstall -and $installedGate.Satisfied){
            $forceReplayInstalledGate=Test-PnPForceReplayAllowed -Package $pkg -GateResult $installedGate -InstalledDrivers $gateDrivers -InstalledSoftware $gateSoftware
            if($forceReplayInstalledGate){Write-Log "FORCE OFFLINE REPLAY: '$($pkg.Title)' matches the installed version exactly; allowing an in-place repair/reinstall." 'WARN'}
        }
        if($installedGate.Satisfied -and -not $script:ForceReconcile -and -not $forceReplayInstalledGate){
            $row.DownloadStatus=if(Test-Path $dest){'Downloaded'}else{'NotRequired'}
            $row.InstallStatus='Installed(Detected)'
            $row.LastAction=$installedGate.Reason
            $row.LocalPath=$dest
            $row.Updated=(Get-Date).ToString('o')
            $resumeRows=@($resumeRows|Where-Object{$_.PackageKey -ne $key})+$row
            Save-PackageResumeState -Rows $resumeRows
            Write-Log "  HARD ANTI-REPEAT GATE: '$($pkg.Title)' is already installed at a sufficient version; NO download or installer launch. $($installedGate.Reason)" 'OK'
            if(Test-IsIntelGraphicsPackage -Package $pkg){
                if(-not (Invoke-IntelGraphicsCommandCenterGate)){
                    $stopped=$true
                    break
                }
            }
            continue
        }

        $fingerprint=Get-PackageInstallFingerprint -Package $pkg -Devices @($Devices)
        # Persistent ledger is authoritative evidence that this exact package/device/version
        # completed successfully in a prior invocation. This prevents replay after a reboot
        # even when a legacy resume row was stale or duplicated. Live version gates above
        # still take precedence for independently detected newer driver/software versions.
        $ledgerHit=@($installLedger | Where-Object { ([string]$_.Fingerprint).ToLowerInvariant() -eq $fingerprint.ToLowerInvariant() -and [int]$_.ExitCode -in @(0,3010,1641,1) })
        if($ledgerHit.Count -gt 0 -and -not $script:ForceReconcile -and -not $script:ForceOfflineInstall){
            $row.DownloadStatus=if(Test-Path $dest){'Downloaded'}else{'NotRequired'}
            $row.InstallStatus='Installed(LedgerVerified)'
            $row.LastAction='Persistent SHA/device/version install ledger confirms a prior successful installer completion; duplicate launch suppressed after resume.'
            $row.LocalPath=$dest;$row.Updated=(Get-Date).ToString('o')
            $resumeRows=@($resumeRows|Where-Object{$_.PackageKey -ne $key})+$row;Save-PackageResumeState -Rows $resumeRows
            Write-Log "PERSISTENT ANTI-REPEAT: '$($pkg.Title)' matches a previously successful install fingerprint. Installer launch suppressed." 'OK'
            continue
        }
        if($currentRunFingerprints.ContainsKey($fingerprint)){
            $row.DownloadStatus=if(Test-Path $dest){'Downloaded'}else{'NotRequired'}
            $row.InstallStatus='Installed(CurrentRunDuplicate)'
            $row.LastAction='Same package/device/version fingerprint already launched successfully in this run; duplicate launch suppressed'
            $row.LocalPath=$dest
            $row.Updated=(Get-Date).ToString('o')
            $resumeRows=@($resumeRows|Where-Object{$_.PackageKey -ne $key})+$row
            Save-PackageResumeState -Rows $resumeRows
            Write-Log "  ANTI-REPEAT: identical package/device/version fingerprint already completed during this run; second launch suppressed: $($pkg.Title)" 'OK'
            continue
        }

        if([string]$row.InstallStatus -match '^Installed' -and -not $script:ForceReconcile -and -not $script:ForceOfflineInstall){
            Write-Log "  Resume directory/state check: this package is already recorded as installed; skipping installer launch." 'OK'
            if(Test-IsIntelGraphicsPackage -Package $pkg){
                if(-not (Invoke-IntelGraphicsCommandCenterGate)){
                    $stopped=$true
                    break
                }
            }
            continue
        }

        # v14 authoritative post-reboot reconciliation: if the package was installed
        # manually, by Windows Update, or in a different order, the live driver/software
        # inventory wins over the historical package counter.
        $script:CurrentLiveDevices=@($Devices)
        $live=Test-AsusPackageAlreadySatisfied -Package $pkg -InstalledDrivers $gateDrivers -InstalledSoftware $gateSoftware
        $forceReplayLiveGate=$false
        if($script:ForceOfflineInstall -and $live.Satisfied){
            $forceReplayLiveGate=Test-PnPForceReplayAllowed -Package $pkg -GateResult $live -InstalledDrivers $gateDrivers -InstalledSoftware $gateSoftware
            if($forceReplayLiveGate){Write-Log "FORCE OFFLINE REPLAY: live reconciliation confirms an exact installed version for '$($pkg.Title)'; allowing an in-place repair/reinstall." 'WARN'}
        }
        if($live.Satisfied -and -not $script:ForceReconcile -and -not $forceReplayLiveGate){
            $row.DownloadStatus=if(Test-Path $dest){'Downloaded'}else{'NotRequired'}
            $row.InstallStatus='Installed(Detected)'
            $row.LastAction=$live.Reason
            $row.LocalPath=$dest
            $row.Updated=(Get-Date).ToString('o')
            $resumeRows=@($resumeRows|Where-Object{$_.PackageKey -ne $key})+$row
            Save-PackageResumeState -Rows $resumeRows
            Write-Log "  LIVE RECONCILIATION: package already satisfied by installed system component: $($live.Reason). No installer launched." 'OK'
            if(Test-IsIntelGraphicsPackage -Package $pkg){
                if(-not (Invoke-IntelGraphicsCommandCenterGate)){
                    $stopped=$true
                    break
                }
            }
            continue
        }
        $resumeRows=@($resumeRows|Where-Object{$_.PackageKey -ne $key})+$row
        Save-PackageResumeState -Rows $resumeRows

        # Microsoft Store applications are dynamic AppX/MSIX content, not stable ASUS binary archives.
        # NEVER send these URLs through Invoke-FileDownloadWithProgress or compare their live Store payload
        # against the static ASUS catalog SHA-256. NVIDIA documents that NVIDIA Control Panel is distributed
        # through Microsoft Store, and ASUS exposes the same package as an application entry on G635LW.
        if(Test-PackageIsMicrosoftStoreApp -Package $pkg){
            $storeDef=Get-StoreAppDefinitionForAsusPackage -Package $pkg
            Write-Log ("ASUS package {0}/{1}: {2} {3} [MICROSOFT STORE APPLICATION - NO ASUS SHA DOWNLOAD]" -f $index,$packages.Count,$pkg.Title,$pkg.Version) 'INFO'
            if(-not $storeDef){
                $row.InstallStatus='SkippedOptionalStore(UnknownMapping)';$row.LastAction='Optional Store package had no safe product ID mapping; skipped without blocking driver/OEM completion';$row.Updated=(Get-Date).ToString('o')
                $resumeRows=@($resumeRows|Where-Object{$_.PackageKey -ne $key})+$row;Save-PackageResumeState -Rows $resumeRows
                Write-Log "[$($pkg.Title)] Microsoft Store package has no known product ID mapping. Skipping this optional companion without blocking the package sequence." 'WARN'
                continue
            }
            Write-Log "[$($storeDef.Name)] Store product ID: $($storeDef.Id). ASUS catalog SHA-256 is intentionally not applied to this dynamic Store delivery." 'INFO'
            if(-not (Test-CompanionPrerequisitesSatisfied -Package $pkg -InstalledDrivers $InstalledDrivers)){
                $row.DownloadStatus='NotApplicable(Store)';$row.InstallStatus='SkippedOptionalStore(Prerequisite)';$row.LastAction='Optional Store companion prerequisite not present; skipped without blocking driver/OEM completion';$row.Updated=(Get-Date).ToString('o')
                $resumeRows=@($resumeRows|Where-Object{$_.PackageKey -ne $key})+$row;Save-PackageResumeState -Rows $resumeRows
                Write-Log "[$($pkg.Title)] Optional Store companion prerequisite is not installed. Skipping this Store app and continuing with the remaining packages." 'WARN'
                continue
            }
            $localStoreDir=''
            if(Test-StoreAppInstalled -Package $pkg){
                Write-Log "[$($storeDef.Name)] Already installed; no Store download required." 'OK'
            } else {
                $localStoreDir=Join-Path $asusDir ('Microsoft Store - '+(($storeDef.Name) -replace '[\/:*?"<>|]','_'))
                $localInstalled=Install-DownloadedStorePayload -Directory $localStoreDir -NamePattern ([string]$storeDef.Pattern)
                if($localInstalled){
                    Write-Log "[$($storeDef.Name)] Installed from the previously downloaded local Store payload. No network download is permitted during installation." 'OK'
                    if($script:UPnPDevicesInstall){
                        $storePayload=Get-ChildItem -LiteralPath $localStoreDir -Recurse -File -ErrorAction SilentlyContinue|Where-Object{$_.Extension -in @('.appx','.appxbundle','.msix','.msixbundle')}|Sort-Object FullName|Select-Object -First 1
                        if($storePayload){$storeCheckpoint=Register-PnPInstallCompletion -Label $storeDef.Name -Path $storePayload.FullName -SourceArchivePath $storePayload.FullName -Version ([string]$pkg.Version) -ExitCode 0;if($storeCheckpoint.BatchRebootRequired){[void](Invoke-PnPBatchRestart)}}
                    }
                } else {
                if($script:UPnPDevicesInstall){
                    $row.DownloadStatus='NotAvailableOffline(Store)';$row.InstallStatus='SkippedOptionalStore(PnPDevicesInstall)';$row.LastAction='No matching archived AppX/MSIX payload was available; online Microsoft Store transactions are excluded in device-only mode';$row.Updated=(Get-Date).ToString('o')
                    $resumeRows=@($resumeRows|Where-Object{$_.PackageKey -ne $key})+$row;Save-PackageResumeState -Rows $resumeRows
                    Write-Log "[$($storeDef.Name)] No matching local Store payload is available. Skipping the online transaction and continuing with device packages." 'INFO';continue
                }
                if(Test-Path -LiteralPath (Join-Path $DownloadRoot 'ALL-CONTENT-DOWNLOAD-COMPLETE.json')){
                    Write-Log "[$($storeDef.Name)] No offline Store payload is present. Using the normal Microsoft Store install transaction for the signed-in interactive user; no winget download/license-authentication flow will be invoked." 'INFO'
                }
                $winget=Get-Command winget.exe -ErrorAction SilentlyContinue
                if(-not $winget){
                    $row.InstallStatus='SkippedOptionalStore(WinGetUnavailable)';$row.LastAction='Optional Store companion skipped because WinGet/App Installer was unavailable';$row.Updated=(Get-Date).ToString('o')
                    $resumeRows=@($resumeRows|Where-Object{$_.PackageKey -ne $key})+$row;Save-PackageResumeState -Rows $resumeRows
                    Write-Log "[$($storeDef.Name)] WinGet is unavailable. Deferring this Store application without treating it as a driver failure." 'WARN';continue
                }
                if(-not (Initialize-MicrosoftStoreForCurrentUser)){
                    $row.InstallStatus='SkippedOptionalStore(StoreNotReady)';$row.LastAction='Optional Store companion skipped because Microsoft Store was not ready';$row.Updated=(Get-Date).ToString('o')
                    $resumeRows=@($resumeRows|Where-Object{$_.PackageKey -ne $key})+$row;Save-PackageResumeState -Rows $resumeRows
                    Write-Log "[$($storeDef.Name)] Microsoft Store is not ready. Deferring the Store application and continuing with remaining packages." 'WARN';continue
                }
                try {
                    $row.InstallStatus='Installing';$row.LastAction='Microsoft Store installation launched';$row.Updated=(Get-Date).ToString('o');$resumeRows=@($resumeRows|Where-Object{$_.PackageKey -ne $key})+$row;Save-PackageResumeState -Rows $resumeRows
                    $storeResult=Invoke-WingetMsStoreInstall -WingetPath $winget.Source -PackageId $storeDef.Id -Exact -Silent -TimeoutSeconds 180
                    $wcode=[int]$storeResult.ExitCode
                    if($wcode -notin @(0,3010)){
                        $row.InstallStatus="SkippedOptionalStore(StoreExit:$wcode)";$row.LastAction='Optional Store installation did not complete; skipped without blocking driver/OEM completion';$row.Updated=(Get-Date).ToString('o')
                        $resumeRows=@($resumeRows|Where-Object{$_.PackageKey -ne $key})+$row;Save-PackageResumeState -Rows $resumeRows
                        Write-Log "[$($storeDef.Name)] Microsoft Store installation returned exit code $wcode. Marking the optional companion skipped and continuing; this Store app will not become the resume blocker." 'WARN';continue
                    }
                    # Store companion reboot hints are not promoted to a mandatory driver/package reboot.
                    Write-Log "[$($storeDef.Name)] Microsoft Store installation completed with exit code $wcode." 'OK'
                } catch {
                    $row.InstallStatus='SkippedOptionalStore(InstallException)';$row.LastAction='Optional Store installation exception; skipped without blocking driver/OEM completion';$row.Updated=(Get-Date).ToString('o');$resumeRows=@($resumeRows|Where-Object{$_.PackageKey -ne $key})+$row;Save-PackageResumeState -Rows $resumeRows
                    Write-Log "[$($storeDef.Name)] Optional Store installation failed: $($_.Exception.Message). Continuing with the next package." 'WARN';continue
                }
                }
            }
            # Store companions are never launched. Verify the AppX identity once more;
            # if WinGet returned success without registration, mark the app optional/skipped.
            if(Test-StoreAppInstalled -Package $pkg){
                $row.DownloadStatus='NotApplicable(Store)';$row.InstallStatus='Installed(Store)';$row.LastAction='Microsoft Store companion is registered in AppX; no GUI launch or Store UI required'
                $installLedger=Add-PackageInstallLedgerEntry -Ledger $installLedger -Package $pkg -Fingerprint $fingerprint -ExitCode 0
                Save-PackageInstallLedger -Rows $installLedger
                Write-Log "[$($storeDef.Name)] AppX registration verified. No Store page or application launch; continuing to the next package." 'OK'
            } else {
                $row.DownloadStatus='NotApplicable(Store)';$row.InstallStatus='SkippedOptionalStore(Unverified)';$row.LastAction='WinGet result did not produce verifiable AppX registration; optional Store app skipped'
                Write-Log "[$($storeDef.Name)] AppX registration is still not verifiable. Skipping this optional Store app; continuing the full driver/OEM workflow." 'WARN'
            }
            $row.Updated=(Get-Date).ToString('o')
            $resumeRows=@($resumeRows|Where-Object{$_.PackageKey -ne $key})+$row;Save-PackageResumeState -Rows $resumeRows
            continue
        }

        Write-Log ("ASUS package {0}/{1}: {2} {3}"-f $index,$packages.Count,$pkg.Title,$pkg.Version) 'INFO'
        Write-Log "  Persistent local path: $dest" 'INFO'

        # Directory is authoritative. If a valid file is already there, NEVER download it again.
        $fileReady=$false
        if(Test-Path $dest){
            try{
                $len=(Get-Item $dest).Length
                if($len -gt 0){
                    if([string]$pkg.SHA256 -match '^[A-Fa-f0-9]{64}$'){
                        $actual=(Get-FileHash -LiteralPath $dest -Algorithm SHA256).Hash
                        if($actual -eq ([string]$pkg.SHA256).ToUpperInvariant()){$fileReady=$true;Write-Log "  Directory check: existing package is SHA-256 valid; download skipped." 'OK'}
                        else{Write-Log '  Directory check: existing file does not match the current ASUS SHA-256; treating it as a stale archive file and downloading the current package to its version/hash-specific path.' 'INFO';Remove-Item $dest -Force -ErrorAction SilentlyContinue}
                    }else{$fileReady=$true;Write-Log "  Directory check: existing non-empty package retained; vendor SHA-256 was not exposed." 'OK'}
                }
            }catch{Write-Log "  Directory check failed: $($_.Exception.Message)" 'WARN'}
        }
        if(-not$fileReady){
            $globalMarker=Join-Path $DownloadRoot 'ALL-CONTENT-DOWNLOAD-COMPLETE.json'
            if(Test-Path -LiteralPath $globalMarker){
                $row.DownloadStatus='MissingAfterDownloadPhase';$row.LastAction='Global download phase was complete but the archived file is missing; installation is blocked rather than downloading during the install phase.';$row.Updated=(Get-Date).ToString('o');$resumeRows=@($resumeRows|Where-Object{$_.PackageKey -ne $key})+$row;Save-PackageResumeState -Rows $resumeRows;Write-Log '  INSTALLATION BLOCKED: the global download marker exists but this package file is missing. No network download is permitted during installation.' 'ERROR';$stopped=$true;break
            }
            $row.DownloadStatus='Downloading';$row.LastAction='Download started';$row.Updated=(Get-Date).ToString('o');$resumeRows=@($resumeRows|Where-Object{$_.PackageKey -ne $key})+$row;Save-PackageResumeState -Rows $resumeRows
            if(Invoke-FileDownloadWithProgress -Uri $pkg.DownloadUrl -Destination $dest -Label("ASUS $index/$($packages.Count) - $($pkg.Title)") -ExpectedSHA256([string]$pkg.SHA256)){$downloaded++;$row.DownloadStatus='Downloaded';$row.LastAction='Download completed';$row.LocalPath=$dest}else{$row.DownloadStatus='Failed';$row.LastAction='Download failed';$row.Updated=(Get-Date).ToString('o');$resumeRows=@($resumeRows|Where-Object{$_.PackageKey -ne $key})+$row;Save-PackageResumeState -Rows $resumeRows;Write-Log '  Package download failed; stopping here so the next run resumes at THIS package.' 'WARN';$stopped=$true;break}
        }else{$row.DownloadStatus='Downloaded'}

        # Persist the successful download BEFORE opening the installer. This makes the file survive
        # a deferred reboot or a package that cannot be installed with a verified unattended mode.
        $row.LocalPath=$dest;$row.InstallStatus='ReadyToInstall';$row.LastAction='Download checkpoint saved';$row.Updated=(Get-Date).ToString('o');$resumeRows=@($resumeRows|Where-Object{$_.PackageKey -ne $key})+$row;Save-PackageResumeState -Rows $resumeRows
        Set-PnPInstallCheckpointCurrent -Status 'Downloaded' -Label ([string]$pkg.Title) -Path $dest -SourceArchivePath $dest -Version ([string]$pkg.Version)

        if(-not $hardwareApplicable){
            $row.InstallStatus='NotApplicable';$row.LastAction='Official package archived, but its hardware association does not match the STAGE 06 baseline; installer not launched';$row.Updated=(Get-Date).ToString('o');$resumeRows=@($resumeRows|Where-Object{$_.PackageKey -ne $key})+$row;Save-PackageResumeState -Rows $resumeRows
            Write-Log "  INSTALL GATE: '$($pkg.Title)' was downloaded from ASUS and retained in the complete official bundle, but its hardware association does not match the STAGE 06 hardware baseline. It will NOT be forced onto a different hardware variant." 'INFO'
            continue
        }

        if(-not (Test-PackageLooksLikeDriver -Package $pkg)){
            if(-not (Test-CompanionPrerequisitesSatisfied -Package $pkg -InstalledDrivers $InstalledDrivers)){
                $row.InstallStatus='DeferredPrerequisite';$row.LastAction='Companion deferred until driver prerequisite is installed';$row.Updated=(Get-Date).ToString('o');$resumeRows=@($resumeRows|Where-Object{$_.PackageKey -ne $key})+$row;Save-PackageResumeState -Rows $resumeRows
                Write-Log "[$($pkg.Title)] STOPPING before companion software because its required device driver is not detected as installed." 'WARN';$stopped=$true;break
            }
            Write-Log "COMPANION GATE: $($pkg.Title) has passed its device-driver prerequisite check; launching companion software now." 'OK'
        }

        # The Desktop archive is a real filesystem path. If Desktop is backed up by OneDrive,
        # the package must still be physically present before an installer is launched. Microsoft
        # documents that OneDrive can make files online-only, so verify local availability here.
        try{
            $destItem=Get-Item -LiteralPath $dest -Force -ErrorAction Stop
            if(($destItem.Attributes -band [IO.FileAttributes]::Offline) -ne 0){
                Write-Log "Package file is marked offline-only by Windows/OneDrive: $dest. Mark this archive 'Always keep on this device' before continuing." 'WARN'
                $row.InstallStatus='DeferredLocalFile';$row.LastAction='Package exists but is not locally available';$row.Updated=(Get-Date).ToString('o');$resumeRows=@($resumeRows|Where-Object{$_.PackageKey -ne $key})+$row;Save-PackageResumeState -Rows $resumeRows; $stopped=$true; break
            }
        }catch{
            Write-Log "Local package verification failed before installer launch: $dest -- $($_.Exception.Message)" 'WARN'
            $row.InstallStatus='DeferredLocalFile';$row.LastAction='Package path could not be opened locally';$row.Updated=(Get-Date).ToString('o');$resumeRows=@($resumeRows|Where-Object{$_.PackageKey -ne $key})+$row;Save-PackageResumeState -Rows $resumeRows; $stopped=$true; break
        }

        $installer=Get-InstallerFromPackage -PackagePath $dest -ExtractDirectory $extract
        if(-not$installer){
            if($script:UPnPDevicesInstall -and (Test-PackageLooksLikeDriver -Package $pkg) -and (Test-Path -LiteralPath $extract -PathType Container)){
                $infInstall=Install-AsusMatchedInfPackage -ExtractDirectory $extract -ArchivePath $dest -Package $pkg -Devices $Devices -InstalledDrivers $InstalledDrivers
                if([int]$infInstall.Installed -gt 0){
                    $installed++
                    $unverifiedSetupFiles=@(Get-ChildItem -LiteralPath $extract -Recurse -File -ErrorAction SilentlyContinue|Where-Object{$_.Extension -ieq '.exe' -and $_.Name -match '(?i)^(setup|install|installer)'} )
                    foreach($unverifiedSetup in $unverifiedSetupFiles){Register-PnPInstallFailure -Label ("{0} companion {1}" -f $pkg.Title,$unverifiedSetup.Name) -Path $unverifiedSetup.FullName -Reason 'No vendor-verified silent/no-restart command was available'}
                    $row.InstallStatus='Installed(PnPDriverStore)';$row.LastAction="$($infInstall.Installed) matching INF file(s) installed with pnputil; unrecognized companion setup files remain archived";$row.Updated=(Get-Date).ToString('o')
                    $installLedger=Add-PackageInstallLedgerEntry -Ledger $installLedger -Package $pkg -Fingerprint $fingerprint -ExitCode 0;Save-PackageInstallLedger -Rows $installLedger
                    $resumeRows=@($resumeRows|Where-Object{$_.PackageKey -ne $key})+$row;Save-PackageResumeState -Rows $resumeRows
                    if($infInstall.RebootRequired){$reboot=$true;break}
                    continue
                }
                $row.InstallStatus='NoSupportedInstaller';$row.LastAction='Driver archive retained; no matched, version-verified INF could be safely installed unattended'
                Register-PnPInstallFailure -Label ([string]$pkg.Title) -Path $dest -Reason 'No matched version-verified INF or approved unattended installer'
            }else{
                $row.InstallStatus='NoFullInstaller';$row.LastAction='No setup executable or MSI with a verified unattended method was found; file retained'
                Register-PnPInstallFailure -Label ([string]$pkg.Title) -Path $dest -Reason 'No approved unattended installer was found'
            }
            $row.Updated=(Get-Date).ToString('o');$resumeRows=@($resumeRows|Where-Object{$_.PackageKey -ne $key})+$row;Save-PackageResumeState -Rows $resumeRows
            Write-Log "No approved unattended installer or safe matching INF install was available for $($pkg.Title); downloaded files remain in the offline folder." 'WARN'
            continue
        }

        # Full mode force-reconciles. PnP device-only mode applies the captured live
        # same/newer-version gate before any package installer is launched.
        $finalVersionGate=Test-AsusPackageAlreadySatisfied -Package $pkg -InstalledDrivers $gateDrivers -InstalledSoftware $gateSoftware
        $forceReplayFinalGate=$false
        if($script:ForceOfflineInstall -and $finalVersionGate.Satisfied){
            $forceReplayFinalGate=Test-PnPForceReplayAllowed -Package $pkg -GateResult $finalVersionGate -InstalledDrivers $gateDrivers -InstalledSoftware $gateSoftware
        }
        if($finalVersionGate.Satisfied -and -not $script:ForceReconcile -and -not $forceReplayFinalGate){
            $row.InstallStatus='Installed(VersionGate)';$row.LastAction=$finalVersionGate.Reason;$row.LocalPath=$dest;$row.Updated=(Get-Date).ToString('o')
            $resumeRows=@($resumeRows|Where-Object{$_.PackageKey -ne $key})+$row;Save-PackageResumeState -Rows $resumeRows
            Write-Log "FINAL VERSION GATE BLOCKED INSTALL: '$($pkg.Title)' was not launched because the live installed component is same/newer or candidate version is unverified. $($finalVersionGate.Reason)" 'OK'
            continue
        }

        # Checkpoint BEFORE launching so an interrupted install remains the first item
        # reconsidered on the next run. Approved launch modes suppress automatic restart.
        $row.InstallStatus='Installing';$row.LastAction='Final live version gate passed; installer launch reserved by package fingerprint';$row.Updated=(Get-Date).ToString('o');$resumeRows=@($resumeRows|Where-Object{$_.PackageKey -ne $key})+$row;Save-PackageResumeState -Rows $resumeRows
        $packageLockPath=Join-Path $DownloadRoot ('ASUS-Package-Lock-'+$fingerprint+'.json')
        $packageLockCreated=$false
        try{
            $lockStream=[System.IO.File]::Open($packageLockPath,[System.IO.FileMode]::CreateNew,[System.IO.FileAccess]::Write,[System.IO.FileShare]::None)
            $lockText=[Text.Encoding]::UTF8.GetBytes((@{Fingerprint=$fingerprint;Title=[string]$pkg.Title;Started=(Get-Date).ToString('o');PID=$PID}|ConvertTo-Json -Compress))
            $lockStream.Write($lockText,0,$lockText.Length);$lockStream.Dispose();$packageLockCreated=$true
        }catch{
            $stale=$false
            try{$lk=Get-Content -LiteralPath $packageLockPath -Raw|ConvertFrom-Json;$owner=[int]$lk.PID;$age=((Get-Date)-[datetime]$lk.Started).TotalMinutes;$ownerAlive=$null -ne (Get-Process -Id $owner -ErrorAction SilentlyContinue);if(-not $ownerAlive -and $age -ge 15){Remove-Item -LiteralPath $packageLockPath -Force -ErrorAction Stop;$stale=$true}}catch{}
            if($stale){try{$lockStream=[System.IO.File]::Open($packageLockPath,[System.IO.FileMode]::CreateNew,[System.IO.FileAccess]::Write,[System.IO.FileShare]::None);$lockText=[Text.Encoding]::UTF8.GetBytes((@{Fingerprint=$fingerprint;Title=[string]$pkg.Title;Started=(Get-Date).ToString('o');PID=$PID}|ConvertTo-Json -Compress));$lockStream.Write($lockText,0,$lockText.Length);$lockStream.Dispose();$packageLockCreated=$true}catch{}}
            if(-not $packageLockCreated){Write-Log "Package launch lock already exists or cannot be created for '$($pkg.Title)'; refusing a duplicate launch. $($_.Exception.Message)" 'WARN';$row.InstallStatus='InstallDeferred(LockExists)';$row.LastAction='Another invocation may be installing this package; lock preserved for manual inspection';$row.Updated=(Get-Date).ToString('o');$resumeRows=@($resumeRows|Where-Object{$_.PackageKey -ne $key})+$row;Save-PackageResumeState -Rows $resumeRows;$stopped=$true;break}
        }
        try{
            if($installer.Kind -eq 'MSI'){$activeMsi=@(Get-Process -Name msiexec -ErrorAction SilentlyContinue);if($activeMsi.Count -gt 0){throw 'Windows Installer is already active (msiexec.exe detected); refusing overlapping MSI execution.'}}
            Write-Log "Running ASUS full setup: $($pkg.Title) using $($installer.Kind). The downloaded file is preserved regardless of installer result." 'STEP'
            $installerRun=Invoke-UnattendedInstaller -Label ([string]$pkg.Title) -Path $installer.Path -Arguments $installer.Arguments -Mode $installer.Kind -WorkingDirectory (Split-Path $dest -Parent) -SourceArchivePath $dest -Version ([string]$pkg.Version)
            $installSkipped=(-not [bool]$installerRun.Launched -and -not [bool]$installerRun.Installed)
            $code=if($installSkipped){-9001}else{[int]$installerRun.ExitCode}
            if($installSkipped){
                if([string]$installerRun.Reason -eq 'RestartSuppressionViolation'){
                    $row.InstallStatus='RestartSuppressionViolation'
                    $row.LastAction='Payload retained; installer launches blocked after an earlier restart-suppression violation'
                    $stopped=$true
                }else{
                    $row.InstallStatus='Skipped(UnattendedNoRestartMode)'
                    $row.LastAction='Payload retained; no approved silent no-restart command line is available'
                }
                $row.Updated=(Get-Date).ToString('o')
                Write-Log "ASUS package '$($pkg.Title)' remains archived because a verified silent/no-restart launch mode is unavailable or a previous restart-suppression violation blocked launches." 'WARN'
            } elseif($code -eq 0 -or $code -eq 3010){
                $installed++
                # v44: complete the same package before moving to the next package. Only extracted
                # configuration/control/utility executables are selected; installer/update/firmware
                # executables are explicitly excluded.
                if($installer.Kind -ne 'MSI' -and (Test-Path -LiteralPath $extract)){
                    $companionCount=Invoke-PackageCompanionExecutables -ExtractDirectory $extract -PrimaryPath $installer.Path -PackageTitle ([string]$pkg.Title)
                    Write-Log "  SETTINGS GATE complete for '$($pkg.Title)': $companionCount unprofiled companion executable(s) remain archived; the next package stays in the serial sequence." 'OK'
                if(Test-IsIntelGraphicsPackage -Package $pkg){
                    if(-not (Invoke-IntelGraphicsCommandCenterGate)){
                        Write-Log "  Intel Graphics Command Center gate failed. No subsequent ASUS package will be downloaded or installed in this invocation." 'ERROR'
                        $stopped=$true
                    }
                }

                }
                # v33: the complete PnP/driver/software enumeration is intentionally NOT repeated
                # after package installation. The original STAGE 06 baseline remains authoritative.
                Write-Log "  One-time baseline policy: no post-install PnP rescan or installed driver/software inventory refresh is performed for '$($pkg.Title)'." 'INFO'
                $currentRunFingerprints[$fingerprint]=$true
                $installLedger=Add-PackageInstallLedgerEntry -Ledger $installLedger -Package $pkg -Fingerprint $fingerprint -ExitCode $code
                Save-PackageInstallLedger -Rows $installLedger
                Write-Log "  ANTI-REPEAT LEDGER: recorded successful package/device/version fingerprint for '$($pkg.Title)'." 'OK'
                $row.InstallStatus="Installed(ForceReconciled:$code)"
                $row.LastAction='Installer completed'
                $row.Updated=(Get-Date).ToString('o')
                [void](Set-OneTimeAppCacheState -Text $oneTimeText -Path $dest -Uri ([string]$pkg.DownloadUrl) -Version ([string]$pkg.Version) -ExpectedSHA256 ([string]$pkg.SHA256) -Downloaded -Installed)
                $pendingAfter=Test-PendingSystemReboot
                if($pendingAfter -or $code -eq 3010){$batchState.PendingReboot=$true}
                Save-AsusPackageBatchState -State $batchState
                Write-Log "Full ASUS setup completed for $($pkg.Title) (exit $code). Any required restart is deferred; continuing the serial install sequence." 'OK'
                if(Invoke-FiveInstallRebootGate -BatchState $batchState -InstalledItemTitle ([string]$pkg.Title)){
                    $reboot=$true
                    $batchState.PendingReboot=$true
                    Save-AsusPackageBatchState -State $batchState
                }
            }else{
                $cancel=($code -in @(2,1223,1602))
                if((Test-NonBlockingAsusPackage -Package $pkg) -and $code -eq 1){
                    $installed++
                    $row.InstallStatus='Installed(ForceReconciled:1-NonBlocking)'
                    $row.LastAction='displayHDR helper returned exit code 1; treated as non-blocking certificate-helper/no-applicable-action result'
                    $row.Updated=(Get-Date).ToString('o')
                    $installLedger=Add-PackageInstallLedgerEntry -Ledger $installLedger -Package $pkg -Fingerprint $fingerprint -ExitCode $code
                    Save-PackageInstallLedger -Rows $installLedger
                    Write-Log "ASUS setup for '$($pkg.Title)' returned exit code 1. ASUS describes displayHDR as an HDR-certificate helper; for this optional helper only, exit 1 is treated as non-blocking and is NOT left as the resume point. The downloaded package remains preserved." 'WARN'
                    $pendingAfter=Test-PendingSystemReboot
                    if($pendingAfter){
                        $batchState.PendingReboot=$true
                    }
                    Save-AsusPackageBatchState -State $batchState
                    if(Invoke-FiveInstallRebootGate -BatchState $batchState -InstalledItemTitle ([string]$pkg.Title)){
                        $reboot=$true
                        $batchState.PendingReboot=$true
                        Save-AsusPackageBatchState -State $batchState
                    }
                }else{
                    $row.InstallStatus=if($cancel){"Cancelled($code)"}else{"Failed($code)"}
                    $row.LastAction=if($cancel){'User/installer cancellation; package preserved'}else{'Installer failure; package preserved'}
                    $row.Updated=(Get-Date).ToString('o')
                    if($code -eq 1641){$script:UnattendedRestartViolation=$true;$row.InstallStatus='RestartSuppressionViolation(1641)';$row.LastAction='Installer reported that a restart was initiated despite the no-restart launch policy'}
                    Write-Log "ASUS setup for '$($pkg.Title)' returned exit code $code. The downloaded package remains in the Desktop archive and THIS package is now the resume point." 'WARN'
                    $stopped=$true
                }
            }
        }catch{
            $row.InstallStatus='InstallException';$row.LastAction='Installer exception; package preserved';$row.Updated=(Get-Date).ToString('o');Write-Log "ASUS full setup failed for '$($pkg.Title)': $($_.Exception.Message). The package is preserved and this package remains the resume point." 'WARN';$stopped=$true
        }
        if($packageLockCreated){try{Remove-Item -LiteralPath $packageLockPath -Force -ErrorAction Stop}catch{Write-Log "Could not remove package lock '$packageLockPath': $($_.Exception.Message)" 'WARN'}}
        $resumeRows=@($resumeRows|Where-Object{$_.PackageKey -ne $key})+$row;Save-PackageResumeState -Rows $resumeRows
        if($stopped){break}
        if($reboot){
            Write-Log "Package $($pkg.Title) requires/initiated a reboot. State has been checkpointed; the next startup will resume by checking this package and then continue with the following package." 'WARN'
            break
        }
    }
    Export-DownloadManifest -Packages $packages
    Write-Log "ASUS full-package phase: $downloaded newly downloaded, $installed successfully installed. Resume state: $(Join-Path $DownloadRoot 'ASUS-Package-Resume-State.json')" 'OK'
    return [pscustomobject]@{Installed=$installed;Downloaded=$downloaded;RebootRequired=$reboot;DeferredReboot=$deferredReboot;DeferredStore=$deferredStore;StoppedForInstallerFailure=($stopped -and -not $deferredReboot);Completed=(!$stopped -and !$reboot -and $index -ge $packages.Count)}
}

function Get-HardwareVendor {
    param([Parameter(Mandatory)]$Device)
    $id = [string]$Device.PNPDeviceID
    if ($id -match 'VEN_10DE') { return 'NVIDIA' }
    if ($id -match 'VEN_8086') { return 'Intel' }
    if ($id -match 'VEN_10EC') { return 'Realtek' }
    if ($id -match '(?i)VEN_1002') { return 'AMD' }
    if ($id -match 'VEN_1022') { return 'AMD' }
    if ([string]$Device.Manufacturer -match '(?i)GIGABYTE|GIGA-BYTE') { return 'Gigabyte' }
    if ([string]$Device.Manufacturer -match '(?i)Micro[- ]?Star|Microstar|\bMSI\b') { return 'MSI' }
    if ($id -match 'VEN_14C3') { return 'MediaTek' }
    if ($id -match 'VEN_168C|VEN_17CB') { return 'Qualcomm' }
    if ($id -match 'VEN_13D3') { return 'AzureWave' }
    # USB vendor IDs are hexadecimal VID values in USB\VID_xxxx&PID_xxxx identifiers.
    # These mappings are used for classification/logging and for the small set of safe
    # manufacturer utility profiles below; they never imply that a third-party driver is safe.
    if ($id -match '(?i)^USB\\VID_046D&') { return 'Logitech' }
    if ($id -match '(?i)^USB\\VID_1532&') { return 'Razer' }
    if ($id -match '(?i)^USB\\VID_1B1C&') { return 'Corsair' }
    if ($id -match '(?i)^USB\\VID_1038&') { return 'SteelSeries' }
    if ($id -match '(?i)^USB\\VID_0D8C&') { return 'C-Media' }
    if ($id -match '(?i)^USB\\VID_0499&') { return 'Yamaha' }
    if ($id -match '(?i)^USB\\VID_0E8D&') { return 'MediaTek' }
    if ($id -match '(?i)^USB\\VID_18D1&') { return 'Google' }
    if ($id -match '(?i)^USB\\VID_04E8&') { return 'Samsung' }
    if ($id -match '(?i)^USB\\VID_12D1&') { return 'Huawei' }
    if ($id -match '(?i)^USB\\VID_2A70&') { return 'OnePlus' }
    if ($id -match '(?i)^USB\\VID_2717&') { return 'Xiaomi' }
    if ($id -match '(?i)^USB\\VID_22D9&') { return 'OPPO' }
    if ($id -match '(?i)^USB\\VID_2D95&') { return 'vivo' }
    if ($id -match '(?i)^USB\\VID_05AC&') { return 'Apple' }
    if ($id -match '(?i)^USB\\VID_045E&') { return 'Microsoft' }
    if ($id -match '(?i)^USB\\VID_0BDA&') { return 'Realtek USB' }
    if ([string]$Device.Manufacturer -match '(?i)NVIDIA') { return 'NVIDIA' }
    if ([string]$Device.Manufacturer -match '(?i)Intel') { return 'Intel' }
    if ([string]$Device.Manufacturer -match '(?i)Realtek') { return 'Realtek' }
    if ([string]$Device.Manufacturer -match '(?i)AMD|Advanced Micro Devices|\bATI\b') { return 'AMD' }
    return 'Other'
}

function Invoke-OfficialPageDownload {
    param(
        [Parameter(Mandatory)][string]$Vendor,
        [Parameter(Mandatory)][string]$PageUrl,
        [Parameter(Mandatory)][string[]]$LinkPatterns,
        [Parameter(Mandatory)][string]$Destination
    )
    try {
        Write-Log "[$Vendor] Checking official vendor page: $PageUrl"
        $r = Invoke-WebRequest -Uri $PageUrl -UseBasicParsing -TimeoutSec 60 -Headers @{
            'User-Agent'='Mozilla/5.0 (Windows NT 10.0; Win64; x64) ROG-G635LW-Installer-v64'
            'Accept'='text/html,application/xhtml+xml,*/*'
        }
        $html = [string]$r.Content
        $hrefs = [regex]::Matches($html,'(?i)href\s*=\s*["'']([^"'']+)["'']') | ForEach-Object { $_.Groups[1].Value }
        $candidate = $null
        foreach ($pattern in $LinkPatterns) {
            $candidate = $hrefs | Where-Object { $_ -match $pattern -and $_ -match '(?i)https?://|^/' } | Select-Object -First 1
            if ($candidate) { break }
        }
        if (-not $candidate) {
            # Some official pages expose the download in a data attribute instead of href.
            $matches = [regex]::Matches($html,'(?i)(https?://[^"''\s<>]+\.(?:exe|msi)(?:\?[^"''\s<>]*)?)')
            foreach ($pattern in $LinkPatterns) {
                $candidate = $matches | ForEach-Object { $_.Groups[1].Value } | Where-Object { $_ -match $pattern } | Select-Object -First 1
                if ($candidate) { break }
            }
        }
        if (-not $candidate) {
            Write-Log "[$Vendor] No direct official installer link could be extracted; nothing will be downloaded from a third-party site." 'WARN'
            return $false
        }
        if ($candidate -match '^/') { $candidate = ([uri]$PageUrl).GetLeftPart([System.UriPartial]::Authority) + $candidate }
        Write-Log "[$Vendor] Official installer located: $candidate"
        return (Invoke-FileDownloadWithProgress -Uri $candidate -Destination $Destination -Label "$Vendor official installer" -ExpectedSHA256 '' -Referer $PageUrl)
    } catch {
        Write-Log "[$Vendor] Official download failed: $($_.Exception.Message)" 'WARN'
        return $false
    }
}

function Test-AsusDeviceCovered {
    param(
        [Parameter(Mandatory)]$Device,
        [Parameter(Mandatory)]$AsusPackages
    )

    $deviceName = [string]$Device.Name
    $manufacturer = [string]$Device.Manufacturer
    $pnp = [string]$Device.PNPDeviceID
    if (-not $deviceName -and -not $pnp) { return $false }

    foreach ($pkg in $AsusPackages) {
        $rawText = ''
        try { $rawText = ($pkg.Raw | ConvertTo-Json -Depth 20 -Compress) + ' ' + [string]$pkg.Category + ' ' + [string]$pkg.Title } catch {}
        $title = [string]$pkg.Title

        # A package is considered an exact device match only when ASUS exposes
        # device metadata containing the device name, PNP/HW identifier, or a
        # distinctive manufacturer/device combination. Model-wide generic packages
        # are NOT enough to suppress manufacturer fallback.
        if ($rawText) {
            if ($pnp -and $rawText -match [regex]::Escape($pnp)) { return $true }
            $tokens = @($deviceName -split '[\s\(\),/\-]+') | Where-Object { $_.Length -ge 5 }
            $tokenHits = 0
            foreach ($token in $tokens) {
                if ($rawText -match [regex]::Escape($token)) { $tokenHits++ }
            }
            if ($tokenHits -ge 2 -and $manufacturer) { return $true }
        }
    }
    return $false
}


function Get-DeviceComponentFamily {
    param([Parameter(Mandatory)]$Device)
    $t="$($Device.Name) $($Device.Manufacturer) $($Device.PNPDeviceID) $($Device.HardwareID)"
    switch -Regex ($t) {
        'VEN_10DE|NVIDIA.*(GeForce|RTX|Graphics|Display)' { return 'NVIDIA Graphics' }
        'VEN_8086&DEV_7D67|Intel.*(Graphics|Display|Arc)' { return 'Intel Graphics' }
        'VEN_8086.*(Wireless|WLAN|Wi-?Fi)|Intel.*(Wireless|Wi-?Fi|WLAN)' { return 'Intel Wireless' }
        'Bluetooth.*Intel|Intel.*Bluetooth' { return 'Intel Bluetooth' }
        'VEN_10EC&DEV_8168|VEN_10EC&DEV_8125|Realtek.*(Ethernet|LAN|2\.5GbE|Network)' { return 'Realtek LAN' }
        'HDAUDIO|Realtek.*(Audio|Sound)|Audio.*Realtek' { return 'Realtek Audio' }
        'AMD.*(Radeon|Graphics|Display|VGA)|ATI.*(Radeon|Graphics|Display|VGA)|Radeon|VEN_1002' { return 'AMD Graphics' }
        'VEN_1022|AuthenticAMD|AMD.*(Ryzen|Chipset|Processor|GPIO|PSP|SMBus)' { return 'AMD Ryzen CPU/Chipset' }
        'Intel.*(Rapid Storage|RST|VMD)|VEN_8086.*(467F|7D0B|7D0C|7D0F|7D60|7D63|7D65)' { return 'Intel Rapid Storage/VMD' }
        'Intel.*(Execution Technology|TXT)|Trusted Execution Technology|\bTXT\b' { return 'Intel Trusted Execution Technology' }
        'Intel.*(Management Engine|MEI|CSME)' { return 'Intel Management Engine' }
        'Intel.*(Serial IO|Serial I/O)' { return 'Intel Serial IO' }
        'Intel.*(Innovation Platform Framework|\bIPF\b)|ACPI\\INTC(10[0-9A-F]{2}|35[0-9A-F]{2})|PCI\\VEN_8086&DEV_(AD03|7F23)' { return 'Intel Innovation Platform Framework' }
        'Intel.*(Dynamic Tuning|DTT)' { return 'Intel Dynamic Tuning' }
        'Intel.*(Smart Sound|SST)' { return 'Intel Smart Sound' }
        'Intel.*(Platform Monitoring|PMT)' { return 'Intel Platform Monitoring' }
        'Intel.*(VPU|AI Boost|Neural Processing|NPU)|Vision Processing|\bNPU\b|\bVPU\b' { return 'Intel VPU' }
        'Intel.*Gaussian|GNA' { return 'Intel GNA' }
        'NumberPad|NumPad|Numpad|Numeric Keypad' { return 'ASUS NumberPad' }
        'Touchpad|Precision TouchPad' { return 'Touchpad' }
        'Camera|Webcam|IR Camera' { return 'Camera/IR' }
        'Card Reader|Realtek.*Card' { return 'Card Reader' }
        '^USB\\VID_0E8D&|MediaTek.*USB|MediaTek.*Preloader|MediaTek.*MTP' { return 'MediaTek USB/Phone' }
        '^USB\\VID_046D&|Logitech.*USB' { return 'USB Logitech Peripheral' }
        '^USB\\VID_0D8C&PID_000C&|C-Media USB Headphone Set' { return 'C-Media USB PnP Audio PID-000C' }
        '^USB\\VID_0D8C&PID_(0006|0102)&' { return 'C-Media USB Multi-Channel Audio' }
        '^USB\\VID_0D8C&|C-Media.*USB|USB.*Audio' { return 'USB Audio' }
        '^USB\\VID_0499&|Yamaha.*USB' { return 'USB Yamaha Audio' }
        '^USB\\VID_1532&|Razer.*USB' { return 'USB Razer Peripheral' }
        '^USB\\VID_1B1C&|Corsair.*USB' { return 'USB Corsair Peripheral' }
        '^USB\\VID_1038&|SteelSeries.*USB' { return 'USB SteelSeries Peripheral' }
        '^USB\\VID_|USB.*(MTP|ADB|Fastboot|Composite|HID|Audio|Headset|Mouse|Keyboard|Gamepad|Controller|Serial|Modem|Storage)' { return 'Generic USB Peripheral' }
        default { return '' }
    }
}

function Test-AsusCatalogFamilyCovered {
    param([Parameter(Mandatory)]$Device,[Parameter(Mandatory)]$AsusPackages)
    $family=Get-DeviceComponentFamily -Device $Device
    if(-not $family){ return $false }
    foreach($pkg in @($AsusPackages)){
        if(-not (Test-PackageLooksLikeDriver -Package $pkg)){ continue }
        $pf=Get-PackageComponentFamily -Package $pkg
        if($pf -and $pf -eq $family){ return $true }
    }
    return $false
}

function Get-SystemOemDriverSourceRoutes {
    param([Parameter(Mandatory)][string]$Family)

$familyTerms = switch -Regex ($Family) {
        'Graphics|Display' { '(?i)(graphics|display|video|radeon|geforce|nvidia|intel.*arc|amd)' ; break }
        'Wireless|Bluetooth|Network|LAN' { '(?i)(wireless|wi-?fi|wlan|bluetooth|network|ethernet|lan)' ; break }
        'Audio|Sound' { '(?i)(audio|sound|codec|speaker|microphone)' ; break }
        'Chipset|Processor|Ryzen|AMD' { '(?i)(chipset|processor|ryzen|amd|platform)' ; break }
        default { '(?i)(driver|device|system|software)' }
    }
    $patterns=@("$familyTerms.*\.(exe|msi|zip)(\?|$)")
    $routes=@()
    switch($script:OemBrand){
        'HP' {
            $premiumLabel=if($script:SystemModel -match '(?i)OMEN'){'HP OMEN driver support'}else{'HP product driver support'}
            $routes+=@([pscustomobject]@{Vendor='HP';Family=$Family;PageUrl='https://support.hp.com/us-en/drivers';IsSystemOemPortal=$true;LinkPatterns=$patterns;FilePatterns=@('(?i).*\.(exe|msi|zip)$');Arguments='';Description="$premiumLabel, selected using the detected product model"})
            $routes+=@([pscustomobject]@{Vendor='HP';Family=$Family;PageUrl='https://www.hp.com/us-en/support.html';IsSystemOemPortal=$true;LinkPatterns=$patterns;FilePatterns=@('(?i).*\.(exe|msi|zip)$');Arguments='';Description='HP support fallback'})
        }
        'Lenovo' {
            if($script:SystemModel -match '(?i)Legion'){
                $routes+=@([pscustomobject]@{Vendor='Lenovo Legion';Family=$Family;PageUrl='https://pcsupport.lenovo.com/us/en/products/laptops-and-netbooks/legion-series/downloads/driver-list';IsSystemOemPortal=$true;LinkPatterns=$patterns;FilePatterns=@('(?i).*\.(exe|msi|zip)$');Arguments='';Description='Legion driver list; identify the detected serial/model on Lenovo Support'})
            }
            $routes+=@([pscustomobject]@{Vendor='Lenovo';Family=$Family;PageUrl='https://support.lenovo.com/us/en';IsSystemOemPortal=$true;LinkPatterns=$patterns;FilePatterns=@('(?i).*\.(exe|msi|zip)$');Arguments='';Description='Lenovo support fallback'})
        }
        'Dell' {
            if($script:SystemModel -match '(?i)Alienware'){
                $routes+=@([pscustomobject]@{Vendor='Dell Alienware';Family=$Family;PageUrl='https://www.dell.com/support/home/en-us/products/laptop/laptop_alienware?app=drivers';IsSystemOemPortal=$true;LinkPatterns=$patterns;FilePatterns=@('(?i).*\.(exe|msi|zip)$');Arguments='';Description='Alienware driver store; identify the detected service tag/model on Dell Support'})
            }
            $routes+=@([pscustomobject]@{Vendor='Dell';Family=$Family;PageUrl='https://www.dell.com/support/home/en-us?app=drivers';IsSystemOemPortal=$true;LinkPatterns=$patterns;FilePatterns=@('(?i).*\.(exe|msi|zip)$');Arguments='';Description='Dell Support fallback'})
        }
        'ASUS' {
            if($script:SystemModel -match '(?i)ROG|Republic of Gamers'){
                $routes+=@([pscustomobject]@{Vendor='ASUS ROG';Family=$Family;PageUrl='https://rog.asus.com/support/';IsSystemOemPortal=$true;LinkPatterns=$patterns;FilePatterns=@('(?i).*\.(exe|msi|zip)$');Arguments='';Description='ROG driver support; select the detected model'})
            }
            $routes+=@([pscustomobject]@{Vendor='ASUS';Family=$Family;PageUrl='https://www.asus.com/support/download-center/';IsSystemOemPortal=$true;LinkPatterns=$patterns;FilePatterns=@('(?i).*\.(exe|msi|zip)$');Arguments='';Description='ASUS support fallback'})
        }
        'Gigabyte' {
            $routes+=@([pscustomobject]@{Vendor='GIGABYTE Download Center';Family=$Family;PageUrl='https://www.gigabyte.com/Support/Consumer/Download';IsSystemOemPortal=$true;LinkPatterns=$patterns;FilePatterns=@('(?i).*\.(exe|msi|zip)$');Arguments='';Description='Official GIGABYTE Consumer Download Center; model/serial selection is required'})
            $routes+=@([pscustomobject]@{Vendor='GIGABYTE Support';Family=$Family;PageUrl='https://www.gigabyte.com/support';IsSystemOemPortal=$true;LinkPatterns=$patterns;FilePatterns=@('(?i).*\.(exe|msi|zip)$');Arguments='';Description='Official GIGABYTE support portal fallback'})
        }
        'MSI' {
            $routes+=@([pscustomobject]@{Vendor='MSI Download Center';Family=$Family;PageUrl='https://www.msi.com/support/download';IsSystemOemPortal=$true;LinkPatterns=$patterns;FilePatterns=@('(?i).*\.(exe|msi|zip)$');Arguments='';Description='Official MSI support download portal; exact product model selection is required'})
        }
        'ASRock' {
            $routes+=@([pscustomobject]@{Vendor='ASRock Support';Family=$Family;PageUrl='https://www.asrock.com/support/index.asp?cat=Drivers';IsSystemOemPortal=$true;LinkPatterns=$patterns;FilePatterns=@('(?i).*\.(exe|msi|zip)$');Arguments='';Description='Official ASRock latest drivers portal; board model must be associated with the detected baseboard'})
        }
        'Acer' {
            $routes+=@([pscustomobject]@{Vendor='Acer Support';Family=$Family;PageUrl='https://www.acer.com/us-en/support/drivers-and-manuals';IsSystemOemPortal=$true;LinkPatterns=$patterns;FilePatterns=@('(?i).*\.(exe|msi|zip)$');Arguments='';Description='Official Acer Drivers and Manuals portal; model, serial number, or SNID selection may be required'})
        }
        'Microsoft Surface' {
            $routes+=@([pscustomobject]@{Vendor='Microsoft Surface';Family=$Family;PageUrl='https://support.microsoft.com/en-us/surface/drivers-firmware/download-drivers-and-firmware-for-surface';IsSystemOemPortal=$true;LinkPatterns=$patterns;FilePatterns=@('(?i).*\.(exe|msi|zip)$');Arguments='';Description='Official Surface drivers and firmware page; select the exact Surface model'})
        }
        'Samsung' {
            $routes+=@([pscustomobject]@{Vendor='Samsung Support';Family=$Family;PageUrl='https://www.samsung.com/us/support/downloads/';IsSystemOemPortal=$true;LinkPatterns=$patterns;FilePatterns=@('(?i).*\.(exe|msi|zip)$');Arguments='';Description='Official Samsung Manuals and Software portal; model search and regional availability apply'})
        }
        'Huawei' {
            $routes+=@([pscustomobject]@{Vendor='HUAWEI Support';Family=$Family;PageUrl='https://consumer.huawei.com/en/support/driver-list/';IsSystemOemPortal=$true;LinkPatterns=$patterns;FilePatterns=@('(?i).*\.(exe|msi|zip)$');Arguments='';Description='Official HUAWEI driver list; model/serial lookup or PC Manager may be required'})
        }
        'LG' {
            $routes+=@([pscustomobject]@{Vendor='LG Support';Family=$Family;PageUrl='https://www.lg.com/html/support/software-drivers.html';IsSystemOemPortal=$true;LinkPatterns=$patterns;FilePatterns=@('(?i).*\.(exe|msi|zip)$');Arguments='';Description='Official LG Software and Drivers portal; model and region selection may be required'})
        }
        'Panasonic' {
            $routes+=@([pscustomobject]@{Vendor='Panasonic TOUGHBOOK Support';Family=$Family;PageUrl='https://global-pc-support.connect.panasonic.com/driver';IsSystemOemPortal=$true;LinkPatterns=$patterns;FilePatterns=@('(?i).*\.(exe|msi|zip)$');Arguments='';Description='Official Panasonic PC/Toughbook drivers portal; exact model selection is required'})
        }
        'Dynabook' {
            $routes+=@([pscustomobject]@{Vendor='Dynabook Support';Family=$Family;PageUrl='https://support.dynabook.com/support/driversResults';IsSystemOemPortal=$true;LinkPatterns=$patterns;FilePatterns=@('(?i).*\.(exe|msi|zip)$');Arguments='';Description='Official Dynabook drivers and software portal; model or serial search is required'})
        }
        'Fujitsu' {
            $routes+=@([pscustomobject]@{Vendor='Fujitsu Support';Family=$Family;PageUrl='https://support.ts.fujitsu.com/download';IsSystemOemPortal=$true;LinkPatterns=$patterns;FilePatterns=@('(?i).*\.(exe|msi|zip)$');Arguments='';Description='Official Fujitsu support download portal; regional catalog and model selection apply'})
        }
        'Framework' {
            $routes+=@([pscustomobject]@{Vendor='Framework Support';Family=$Family;PageUrl='https://knowledgebase.frame.work/en-us/bios-and-drivers-downloads-rJ3PaCexh';IsSystemOemPortal=$true;LinkPatterns=$patterns;FilePatterns=@('(?i).*\.(exe|msi|zip)$');Arguments='';Description='Official Framework BIOS and driver bundle index; generation-specific model association is required'})
        }
        'Razer' {
            $routes+=@([pscustomobject]@{Vendor='Razer Support';Family=$Family;PageUrl='https://mysupport.razer.com/app/answers/list';IsSystemOemPortal=$true;LinkPatterns=$patterns;FilePatterns=@('(?i).*\.(exe|msi|zip)$');Arguments='';Description='Official Razer support portal; model-specific driver availability varies'})
        }
    }
    return @($routes)
}

function Get-ManufacturerStoreProfiles {
    param([Parameter(Mandatory)]$Device)
    $family=Get-DeviceComponentFamily -Device $Device
    $vendor=Get-HardwareVendor -Device $Device
    $profiles=New-Object System.Collections.Generic.List[object]

    # Premium gaming-system catalog first, then that same OEM's general support route.
    # These product portals require the machine's model/serial selection. If they do not
    # expose a direct package in HTML, discovery continues to the component vendor's
    # official source; the script never fabricates a package URL.
    foreach($route in @(Get-SystemOemDriverSourceRoutes -Family $family)){
        if([string]$route.Vendor -match '(?i)^Dell'){$route.Arguments='/s'}
        elseif([string]$route.Vendor -eq 'HP'){$route.Arguments='/s'}
        $profiles.Add($route)
    }

    switch($family){
        'NVIDIA Graphics' {
            $profiles.Add([pscustomobject]@{Vendor='NVIDIA';Family=$family;PageUrl='https://www.nvidia.com/en-us/drivers/';LinkPatterns=@('(?i)(nvidia|geforce|display).*\.(exe|zip)(\?|$)');FilePatterns=@('(?i).*(nvidia|geforce|display).*\.(exe|zip)$');Arguments='-s -n';Description='Official NVIDIA graphics driver source; documented silent install and reboot suppression'})
        }
        'Intel Graphics' {
            $profiles.Add([pscustomobject]@{
                Vendor='Intel';Family=$family;PageUrl='https://www.intel.com/content/www/us/en/download/785597/intel-arc-graphics-windows.html'
                LinkPatterns=@('(?i)(gfx|graphics|arc).*\.exe(?:\?|$)','(?i)gfx_win_.*\.exe')
                FilePatterns=@('(?i)(gfx|graphics|arc).*\.exe$')
                Arguments=''
                Description='Intel graphics driver package; only extracted INF/MSI content with an approved no-restart path is installed'
            })
        }
        'Intel Wireless' {
            $profiles.Add([pscustomobject]@{
                Vendor='Intel';Family=$family;PageUrl='https://www.intel.com/content/www/us/en/download/19351/intel-wireless-wi-fi-drivers-for-windows-10-and-windows-11.html'
                LinkPatterns=@('(?i)WiFi-.*-Driver64-Win10-Win11\.exe','(?i)WiFi-.*64.*\.exe')
                FilePatterns=@('(?i)WiFi-.*-Driver64-Win10-Win11\.exe$','(?i)WiFi-.*64.*\.exe$')
                Arguments='-s -norestart'
                Description='Intel Wireless Wi-Fi driver package; documented silent and no-restart switches'
            })
        }
        'Intel Bluetooth' {
            $profiles.Add([pscustomobject]@{
                Vendor='Intel';Family=$family;PageUrl='https://www.intel.com/content/www/us/en/download/18649/intel-wireless-bluetooth-drivers-for-windows-10-and-windows-11.html'
                LinkPatterns=@('(?i)BT-.*-64UWD-Win10-Win11\.exe','(?i)BT-.*64.*\.exe')
                FilePatterns=@('(?i)BT-.*-64UWD-Win10-Win11\.exe$','(?i)BT-.*64.*\.exe$')
                Arguments=''
                Description='Intel Wireless Bluetooth driver package; direct EXE deferred unless a no-restart mode is confirmed'
            })
        }
        'Realtek LAN' {
            $profiles.Add([pscustomobject]@{
                Vendor='Realtek';Family=$family;PageUrl='https://www.realtek.com/Download/List?cate_id=584&menu_id=297'
                LinkPatterns=@('(?i)(Win10|Win11).*Auto.*Installation.*\.(zip|exe)','(?i)(NDIS|NetAdapterCx).*\.(zip|exe)')
                FilePatterns=@('(?i)(Win10|Win11).*Auto.*Installation.*\.(zip|exe)$','(?i)(NDIS|NetAdapterCx).*\.(zip|exe)$')
                Arguments=''
                Description='Realtek PCIe Ethernet controller driver package'
            })
        }
        'Realtek Audio' {
            $profiles.Add([pscustomobject]@{
                Vendor='Realtek';Family=$family;PageUrl='https://www.realtek.com/Download/List?cate_id=593&menu_id=29'
                LinkPatterns=@('(?i)64bits.*Executable.*\.exe','(?i)64bits.*\.zip','(?i)Driver.*64.*\.(zip|exe)')
                FilePatterns=@('(?i)(64bits|64-bit).*\.exe$','(?i)(64bits|64-bit).*\.zip$')
                Arguments=''
                Description='Realtek High Definition Audio driver package'
            })
        }
        'AMD Graphics' {
            $profiles.Add([pscustomobject]@{
                Vendor='AMD';Family=$family;PageUrl='https://www.amd.com/en/support/download/drivers.html'
                LinkPatterns=@('(?i)(amd-software.*(adrenalin|radeon)|whql-amd-software.*(adrenalin|radeon)|auto-detect|graphics).*\.(exe|msi)(\?|$)')
                FilePatterns=@('(?i)whql-amd-software.*\.(exe|msi)$','(?i)amd-software.*(adrenalin|radeon).*\.(exe|msi)$','(?i)(auto-detect|graphics).*\.(exe|msi)$')
                Referer='https://www.amd.com/en/support/download/drivers.html'
                Arguments='-INSTALL'
                Description='Official AMD Radeon/Adrenalin command-line install; intentionally omits AMD -boot so an install cannot request the documented automatic reboot'
            })
        }
        'AMD Ryzen CPU/Chipset' {
            $profiles.Add([pscustomobject]@{
                Vendor='AMD';Family=$family;PageUrl='https://www.amd.com/en/support/downloads/drivers.html/chipsets/laptop-chipsets/amd-ryzen-and-athlon-mobile-chipset.html'
                LinkPatterns=@('(?i)(chipset|ryzen|amd).*\.(exe|msi|zip)(\?|$)')
                FilePatterns=@('(?i)(chipset|ryzen|amd).*\.(exe|msi|zip)$')
                Arguments=''
                Description='Official AMD Ryzen mobile chipset package'
            })
            $profiles.Add([pscustomobject]@{
                Vendor='AMD';Family=$family;PageUrl='https://www.amd.com/en/support/downloads/drivers.html'
                LinkPatterns=@('(?i)(auto.?detect|chipset|ryzen).*\.(exe|msi)(\?|$)')
                FilePatterns=@('(?i)(auto.?detect|chipset|ryzen).*\.(exe|msi)$')
                Arguments=''
                Description='Official AMD chipset/auto-detect fallback'
            })
        }
        'USB Logitech Peripheral' {
            $profiles.Add([pscustomobject]@{Vendor='Logitech';Family=$family;PageUrl='https://support.logi.com/hc/en-us';LinkPatterns=@('(?i)Logi Options|G HUB|GHub|OptionsPlus|Logitech');FilePatterns=@('(?i).*\.(exe|msi)$');Arguments='';Description='Logitech official support; installer links vary by device'} )
        }
        'USB Razer Peripheral' {
            $profiles.Add([pscustomobject]@{Vendor='Razer';Family=$family;PageUrl='https://www.razer.com/synapse-3';LinkPatterns=@('(?i)Razer.*(Synapse|Installer).*\.(exe|msi)$','(?i)Synapse.*\.(exe|msi)$');FilePatterns=@('(?i)Synapse.*\.(exe|msi)$');Arguments='';Description='Razer Synapse official utility'} )
        }
        'USB Corsair Peripheral' {
            $profiles.Add([pscustomobject]@{Vendor='Corsair';Family=$family;PageUrl='https://www.corsair.com/us/en/s/downloads';LinkPatterns=@('(?i)iCUE.*\.(exe|msi)$');FilePatterns=@('(?i)iCUE.*\.(exe|msi)$');Arguments='/S';Description='Corsair iCUE official utility'} )
        }
        'USB SteelSeries Peripheral' {
            $profiles.Add([pscustomobject]@{Vendor='SteelSeries';Family=$family;PageUrl='https://steelseries.com/gg';LinkPatterns=@('(?i)SteelSeriesGG.*\.(exe|msi)$','(?i)GG.*\.(exe|msi)$');FilePatterns=@('(?i)(SteelSeriesGG|GG).*\.(exe|msi)$');Arguments='';Description='SteelSeries GG official utility'} )
        }
        'MediaTek USB/Phone' {
            # MediaTek does not publish one universal Windows consumer USB driver for every phone.
            # Do not guess at a third-party VCOM package. the phone's own
            # MTP/ADB interface remain the authoritative fallback.
        }
        'C-Media USB PnP Audio PID-000C' {
            $profiles.Add([pscustomobject]@{Vendor='C-Media';Family=$family;PageUrl='https://www.cmedia.com.tw/support/download_center';LinkPatterns=@('(?i)(C-?Media|USB.?Audio).*\.zip(?:\?|$)');FilePatterns=@('(?i)(C-?Media|USB.?Audio).*\.zip$');Arguments='';Description='C-Media PID-000C package; exact INF match required'})
            $profiles.Add([pscustomobject]@{Vendor='Softpedia';Family=$family;PageUrl='https://drivers.softpedia.com/dyn-search.php?search=VID_0D8C%20PID_000C';LinkPatterns=@('(?i)(C-?Media|USB.?Audio|wdma).*\.zip(?:\?|$)');FilePatterns=@('(?i)(C-?Media|USB.?Audio|wdma).*\.zip$');Arguments='';Description='Softpedia secondary PID-000C discovery; exact INF match required'})
        }
        'C-Media USB Multi-Channel Audio' {
            $profiles.Add([pscustomobject]@{Vendor='C-Media';Family=$family;PageUrl='https://www.cmedia.com.tw/support/download_center';LinkPatterns=@('(?i)(CM106|multi.?channel|C-?Media).*\.zip(?:\?|$)');FilePatterns=@('(?i)(CM106|multi.?channel|C-?Media).*\.zip$');Arguments='';Description='Separate C-Media multi-channel family; exact INF match required'})
        }
        'USB Audio' {
            # C-Media devices expose the vendor's official download center. The page is parsed
            # for an exact Windows installer only; if C-Media does not expose one for the
            # detected model, no unverified third-party package is guessed.
            if($t -match '(?i)C-?Media|VID_0D8C'){
                $profiles.Add([pscustomobject]@{
                    Vendor='C-Media';Family=$family;PageUrl='https://www.cmedia.com.tw/support/download_center'
                    LinkPatterns=@('(?i)(C-?Media|Xear|USB.?Audio).*\.zip(?:\?|$)')
                    FilePatterns=@('(?i)(C-?Media|Xear|USB.?Audio).*\.zip$')
                    Arguments='/S';Description='C-Media official USB audio driver/software download center'
                })
            }
        }
        'USB Yamaha Audio' {
            # Yamaha publishes an official Yamaha Steinberg USB Driver for supported Yamaha/
            # Steinberg USB audio interfaces. The page is still checked first; the direct URL
            # is only a Yamaha-hosted package and is used as a fallback if the page hides it
            # behind JavaScript.
            $profiles.Add([pscustomobject]@{
                Vendor='Yamaha';Family=$family;PageUrl='https://usa.yamaha.com/support/updates/yamaha-steinberg-usb-driver-for-win.html'
                DirectUri='https://usa.yamaha.com/files/download/software/5/2442685/YSUSB_V219_Win.zip'
                LinkPatterns=@('(?i)YSUSB_V\d+_Win\.zip')
                FilePatterns=@('(?i)YSUSB_V\d+_Win\.zip$')
                Arguments='';Description='Yamaha official Steinberg USB Driver'
            })
        }
        'Generic USB Peripheral' {
            # Generic USB HID/MTP/storage/composite devices normally use Windows in-box drivers or
            # a device-specific package. No third-party driver is guessed from VID/PID alone.
        }
    }

    return $profiles.ToArray()
}

function Get-OfficialPageCandidateLinks {
    param(
        [Parameter(Mandatory)][string]$PageUrl,
        [Parameter(Mandatory)][string[]]$LinkPatterns
    )
    try{
        $r=Invoke-WebRequest -Uri $PageUrl -UseBasicParsing -TimeoutSec 60 -Headers @{
            'User-Agent'='Mozilla/5.0 (Windows NT 10.0; Win64; x64) ROG-G635LW-Installer-v64'
            'Accept'='text/html,application/xhtml+xml,*/*'
        }
        $html=[string]$r.Content
        $hrefs=[regex]::Matches($html,'(?i)(?:href|src|data-url|data-download-url|data-download|data-href|downloadurl|downloadUrl)\s*=\s*["'']([^"'']+)["'']')|ForEach-Object{$_.Groups[1].Value}
        $rawLinks=New-Object System.Collections.Generic.List[string]
        foreach($h in @($hrefs)){
            if([string]$h){
                $clean=[string]$h
                $clean=$clean -replace '\\/','/'
                $clean=$clean -replace '&amp;','&'
                [void]$rawLinks.Add($clean)
            }
        }
        # Modern vendor pages frequently place the actual download URL in JavaScript/JSON
        # rather than in a normal href. Extract both plain and JSON-escaped HTTPS file URLs.
        foreach($m in [regex]::Matches($html,'(?i)https?://[^"''\s<>\\]+?\.(?:exe|msi|zip)(?:\?[^"''\s<>\\]*)?')){[void]$rawLinks.Add($m.Value)}
        foreach($m in [regex]::Matches($html,'(?i)https?:\\\\/\\\\/[^"''\s<>]+?\.(?:exe|msi|zip)(?:\?[^"''\s<>]*)?')){
            $clean=$m.Value -replace '\\/','/'
            [void]$rawLinks.Add($clean)
        }
        $resolved=New-Object System.Collections.Generic.List[string]
        foreach($link in @($rawLinks|Select-Object -Unique)){
            foreach($pattern in $LinkPatterns){
                if($link -match $pattern){
                    try{
                        $u=if($link -match '^https?://'){[uri]$link}else{[uri]::new(([uri]$PageUrl),$link)}
                        [void]$resolved.Add($u.AbsoluteUri)
                    }catch{}
                    break
                }
            }
        }
        return @($resolved|Select-Object -Unique)
    }catch{
        Write-Log "Official manufacturer page lookup failed for ${PageUrl}: $($_.Exception.Message)" 'WARN'
        return @()
    }
}

function Get-PagePackageMetadata {
    param([string]$PageUrl)
    $meta=[pscustomobject]@{Version=$null;ReleaseDate=$null;Html=''}
    try{
        $r=Invoke-WebRequest -Uri $PageUrl -UseBasicParsing -TimeoutSec 60 -Headers @{
            'User-Agent'='Mozilla/5.0 (Windows NT 10.0; Win64; x64) ROG-G635LW-Installer-v64'
        }
        $html=[string]$r.Content;$meta.Html=$html
        $vm=[regex]::Match($html,'(?i)(?:Package Version|Driver Version|Version)\s*[:\-]?\s*</?[^>]*>?\s*(\d+(?:\.\d+){1,4})')
        if(-not $vm.Success){$vm=[regex]::Match($html,'(?i)(?:package version|driver version|version)[^0-9]{0,50}(\d+(?:\.\d+){1,4})')}
        if($vm.Success){$meta.Version=$vm.Groups[1].Value}
        $dm=[regex]::Match($html,'(?i)(?:Date|Release Date|Update Time)\s*[:\-]?\s*</?[^>]*>?\s*([A-Z][a-z]{2,9}\s+\d{1,2},\s+\d{4}|\d{4}/\d{1,2}/\d{1,2})')
        if($dm.Success){try{$meta.ReleaseDate=[datetime]$dm.Groups[1].Value}catch{}}
    }catch{}
    return $meta
}

function Test-ManufacturerPackageAlreadySatisfied {
    param([Parameter(Mandatory)]$Device,[Parameter(Mandatory)]$Candidate,[Parameter(Mandatory)]$InstalledDrivers)
    $ids=@(Get-DeviceHardwareIds -Device $Device)
    $deviceText="$($Device.Name) $($Device.Manufacturer) $($Device.PNPDeviceID)"
    $match=$false
    if($Candidate.HardwareIds){
        foreach($pid in @($Candidate.HardwareIds)){
            $venDev=''
            $vm=[regex]::Match([string]$pid,'(?i)VEN_[0-9A-F]{4}&DEV_[0-9A-F]{4}')
            if($vm.Success){$venDev=$vm.Value}
            foreach($did in $ids){
                if($did -ieq $pid){$match=$true;break}
                if($venDev -and $did -match ('(?i)'+[regex]::Escape($venDev))){$match=$true;break}
            }
            if($match){break}
        }
    }
    # Fail closed: family/page selection alone is not proof of hardware compatibility.
    if(-not $match){return [pscustomobject]@{Satisfied=$false;Reason='Manufacturer candidate did not associate with the live device'}}
    $drivers=@($InstalledDrivers|Where-Object{
        $blob="$($_.DeviceName) $($_.Manufacturer) $($_.DriverProvider) $($_.DeviceID) $($_.HardwareID)"
        ($blob -match [regex]::Escape([string]$Device.Name)) -or
        ($_.DeviceID -and [string]$Device.PNPDeviceID -and [string]$_.DeviceID -ieq [string]$Device.PNPDeviceID)
    })
    foreach($d in $drivers){
        $have=Convert-ToComparableVersion ([string]$d.DriverVersion)
        $want=Convert-ToComparableVersion ([string]$Candidate.Version)
        $haveDate=$null;try{if([string]$d.DriverDate){$haveDate=[datetime]$d.DriverDate}}catch{}
        if($want -and $have -and $have -ge $want){return [pscustomobject]@{Satisfied=$true;Reason="Installed manufacturer driver $($d.DriverVersion) >= candidate $($Candidate.Version)"}}
        if($Candidate.ReleaseDate -and $haveDate -and $haveDate -ge $Candidate.ReleaseDate){return [pscustomobject]@{Satisfied=$true;Reason="Installed manufacturer driver date $($haveDate.ToString('yyyy-MM-dd')) >= candidate release $($Candidate.ReleaseDate.ToString('yyyy-MM-dd'))"}}
        if(-not $want -and -not $Candidate.ReleaseDate){return [pscustomobject]@{Satisfied=$true;Reason="Matching device driver '$($d.DeviceName)' exists, but manufacturer candidate has no comparable version/date; fail-closed downgrade protection blocks overwrite"}}
    }
    return [pscustomobject]@{Satisfied=$false;Reason='Matching device is not at or above the manufacturer candidate version/date'}
}

function Test-InfSupportsLiveDevice {
    param([Parameter(Mandatory)][string]$InfPath,[Parameter(Mandatory)]$Device)
    $deviceIds=@(Get-DeviceHardwareIds -Device $Device | ForEach-Object {[string]$_} | Where-Object {$_ -match '^(?i:USB\\VID_|PCI\\VEN_|HDAUDIO\\|ACPI\\)'})
    if($deviceIds.Count -eq 0){return $false}
    $content=Get-Content -LiteralPath $InfPath -Raw -ErrorAction SilentlyContinue
    if(-not $content){return $false}
    foreach($id in $deviceIds){$escaped=[regex]::Escape($id);if($content -match ('(?im)(?:^|[,\s])"?'+$escaped+'"?(?:[,\s]|$)')){return $true}}
    return $false
}

function Test-SystemOemInstallerSignature {
    param([Parameter(Mandatory)][string]$Path)
    $pattern=switch($script:OemBrand){
        'HP' {'(?i)(HP Inc\.|Hewlett-Packard|HP Development Company)'}
        'Lenovo' {'(?i)Lenovo'}
        'Dell' {'(?i)(Dell Inc\.|Dell Technologies)'}
        'Gigabyte' {'(?i)(GIGABYTE|GIGA-BYTE|GIGA BYTE)'}
        'MSI' {'(?i)(Micro[- ]?Star|Microstar|MSI)'}
        'ASUS' {'(?i)(ASUSTeK|ASUS)'}
        'ASRock' {'(?i)ASRock(?: Inc\.)?'}
        'Acer' {'(?i)Acer(?: Incorporated| Inc\.)?'}
        'Microsoft Surface' {'(?i)Microsoft Corporation'}
        'Samsung' {'(?i)Samsung Electronics'}
        'Huawei' {'(?i)Huawei (?:Technologies|Device)'}
        'LG' {'(?i)LG Electronics'}
        'Panasonic' {'(?i)Panasonic Corporation'}
        'Dynabook' {'(?i)(Dynabook|Toshiba Client Solutions|TOSHIBA Corporation)'}
        'Fujitsu' {'(?i)(FUJITSU LIMITED|Fujitsu Technology Solutions|Fujitsu Client Computing Limited)'}
        'Razer' {'(?i)Razer(?: Inc\.)?'}
        'Framework' {'(?i)Framework Computer'}
        default {'(?!)'}
    }
    try{
        $sig=Get-AuthenticodeSignature -LiteralPath $Path -ErrorAction Stop
        if($sig.Status -eq 'Valid' -and [string]$sig.SignerCertificate.Subject -match $pattern){
            return [pscustomobject]@{Valid=$true;Signer=[string]$sig.SignerCertificate.Subject;Status=[string]$sig.Status}
        }
        return [pscustomobject]@{Valid=$false;Signer=[string]$sig.SignerCertificate.Subject;Status=[string]$sig.Status}
    }catch{
        return [pscustomobject]@{Valid=$false;Signer='';Status=$_.Exception.Message}
    }
}

function Install-OfficialManufacturerDriverStorePass {
    param(
        [Parameter(Mandatory)]$Devices,
        [Parameter(Mandatory)]$AsusPackages,
        [Parameter(Mandatory)]$InstalledDrivers
    )
    if($script:UnattendedRestartViolation){Write-Log 'STAGE 07C blocked because an earlier installer reported a restart-suppression violation.' 'ERROR';return @()}
    Write-Log 'STAGE 07C - Official manufacturer driver-store reconciliation for hardware not already covered by a matching OEM catalog' 'STEP'
    $root=Join-Path $DownloadRoot '02 Official Manufacturer Driver Stores'
    New-Item -ItemType Directory -Force -Path $root|Out-Null
    $seen=@{}
    $sourceCache=@{}
    $results=New-Object System.Collections.Generic.List[object]

    foreach($device in @($Devices)){
        if($script:PnPInstallBatchRebootRequired){break}
        if($script:UnattendedRestartViolation){Write-Log 'Stopping manufacturer-store processing after a restart-suppression violation.' 'ERROR';break}
        if(-not (Test-PackageLooksLikeDriver -Package ([pscustomobject]@{Title=[string]$device.Name;Category='driver';DownloadUrl='driver'}))){continue}
        $family=Get-DeviceComponentFamily -Device $device
        $vendor=Get-HardwareVendor -Device $device
        if(-not $family){Write-Log "[$vendor] No manufacturer-store family mapping for '$($device.Name)' ($($device.PNPDeviceID));" 'INFO';continue}
        $deviceOneTimeText="$vendor $family $($device.Name) $($device.PNPDeviceID) $($device.HardwareID)"
        if($script:ForceReconcile -and $family -in @('NVIDIA Graphics','AMD Graphics') -and (Test-OneTimeAppCacheInstalled -Text $deviceOneTimeText) -and -not $script:OverwriteExisting){
            Write-Log "[$vendor/$family] AppCache confirms this GPU driver category was already installed once; skipping another manufacturer download or installer." 'OK'
            continue
        }

$asusExact=Test-AsusDeviceCovered -Device $device -AsusPackages $AsusPackages
        $asusFamily=Test-AsusCatalogFamilyCovered -Device $device -AsusPackages $AsusPackages
        if($asusExact -or $asusFamily){
            Write-Log "[$vendor/$family] ASUS catalog coverage exists for '$($device.Name)'; manufacturer generic driver store will NOT replace the ASUS OEM package." 'INFO'
            continue
        }

        if($script:HasG635LWCatalogMatch -and $family -eq 'Intel Innovation Platform Framework'){
            Write-Log '[Intel IPF] The dedicated compatible-ASUS dependency checkpoint owns this G635LW family; generic support-page scraping is skipped.' 'INFO'
            continue
        }

        $profiles=@(Get-ManufacturerStoreProfiles -Device $device)
        if($profiles.Count -eq 0){
            Write-Log "[$vendor/$family] No direct manufacturer driver-store profile is available for '$($device.Name)';" 'INFO'
            continue
        }

        foreach($profile in $profiles){
            if($script:PnPInstallBatchRebootRequired){break}
            if($script:UnattendedRestartViolation){Write-Log 'Stopping manufacturer installer processing after a restart-suppression violation.' 'ERROR';break}
            $isSystemOemPortal=($profile.PSObject.Properties.Name -contains 'IsSystemOemPortal' -and [bool]$profile.IsSystemOemPortal)
            $downloadReferer=''
            if($profile.PSObject.Properties.Name -contains 'Referer'){$downloadReferer=[string]$profile.Referer}
            $key="$($profile.Vendor)|$($profile.Family)|$($profile.PageUrl)|$([string]$device.PNPDeviceID)"
            if($seen.ContainsKey($key)){continue};$seen[$key]=$true
            Write-Log "[$($profile.Vendor)/$($profile.Family)] Manufacturer driver store selected for '$($device.Name)': $($profile.PageUrl)" 'STEP'
            $offlineQueuedPackage=$null
            if($script:UPnPDevicesInstall -and -not $script:DownloadAllContentMode){
                $checkpoint=Get-PnPInstallCheckpoint
                $saved=@($checkpoint.ManufacturerPackages|Where-Object{[string]$_.Key -eq $key -and [string]$_.DeviceId -ieq [string]$device.PNPDeviceID}|Select-Object -First 1)
                if($saved.Count -gt 0){
                    $candidateSaved=$saved[0]
                    try{
                        $savedHash=(Get-FileHash -LiteralPath ([string]$candidateSaved.Path) -Algorithm SHA256 -ErrorAction Stop).Hash.ToUpperInvariant()
                        if($savedHash -eq [string]$candidateSaved.SHA256 -and [string]$candidateSaved.URI){$offlineQueuedPackage=$candidateSaved}
                    }catch{}
                    if(-not $offlineQueuedPackage){Write-Log "[$($profile.Vendor)/$($profile.Family)] Saved ProgramData package queue entry failed file/hash verification; live official metadata lookup will be required." 'WARN'}
                }
            }
            $sourceKey=[string]$profile.PageUrl+'|'+[string]$profile.DirectUri+'|'+(@($profile.LinkPatterns)-join '|')
            if($offlineQueuedPackage){
                $meta=[pscustomobject]@{Version=[string]$offlineQueuedPackage.Version;ReleaseDate=$offlineQueuedPackage.ReleaseDate;Html=''}
                $links=@([string]$offlineQueuedPackage.URI)
                Write-Log "[$($profile.Vendor)/$($profile.Family)] Reusing the verified ProgramData offline package queue; no package-page lookup is needed after this reboot." 'OK'
            }elseif($sourceCache.ContainsKey($sourceKey)){
                $meta=$sourceCache[$sourceKey].Metadata
                $links=@($sourceCache[$sourceKey].Links)
            }else{
                $meta=Get-PagePackageMetadata -PageUrl $profile.PageUrl
                $links=@()
                if($profile.PSObject.Properties.Name -contains 'DirectUri' -and [string]$profile.DirectUri){
                    $links=@([string]$profile.DirectUri)
                    Write-Log "[$($profile.Vendor)/$($profile.Family)] Using the manufacturer-published direct package URI configured for this hardware family." 'INFO'
                } else {
                    $links=@(Get-OfficialPageCandidateLinks -PageUrl $profile.PageUrl -LinkPatterns @($profile.LinkPatterns))
                }
                $sourceCache[$sourceKey]=[pscustomobject]@{Metadata=$meta;Links=@($links)}
            }
            if($links.Count -eq 0){
                Write-Log "[$($profile.Vendor)/$($profile.Family)] No direct installer link was exposed by this official page; continuing to the next configured official source. No third-party mirror will be used." 'INFO'
                continue
            }
            $matchedLinks=@()
            foreach($candidateLink in $links){
                foreach($filePattern in @($profile.FilePatterns)){
                    if([string]$candidateLink -match [string]$filePattern){$matchedLinks+=([string]$candidateLink);break}
                }
            }
            if($matchedLinks.Count -eq 0){$matchedLinks=@($links)}
            $uri=$null
            if($isSystemOemPortal){
                # Prefer inspectable ZIPs: extracted INF files must match a live hardware ID
                # before pnputil is allowed to stage the driver. EXE/MSI installers require
                # the detected model text in the package URL, a valid OEM signature, and a
                # separately approved unattended/no-restart mode.
                $zipLink=@($matchedLinks|Where-Object{try{[IO.Path]::GetExtension(([uri]$_).AbsolutePath) -ieq '.zip'}catch{$false}}|Select-Object -First 1)
                if($zipLink.Count -gt 0){$uri=[string]$zipLink[0]}
                if(-not $uri){
                    $modelKey=[regex]::Replace([string]$script:OemSupportModel,'[^A-Za-z0-9]','')
                    $modelBoundLinks=@($matchedLinks|Where-Object{
                        try{
                            $ext=[IO.Path]::GetExtension(([uri]$_).AbsolutePath).ToLowerInvariant()
                            $candidateText=[uri]::UnescapeDataString([string]$_)
                            $candidateKey=[regex]::Replace($candidateText,'[^A-Za-z0-9]','')
                            ($ext -in @('.exe','.msi') -and $modelKey.Length -ge 4 -and $candidateKey.IndexOf($modelKey,[StringComparison]::OrdinalIgnoreCase) -ge 0)
                        }catch{$false}
                    })
                    if($modelBoundLinks.Count -gt 0){$uri=[string]$modelBoundLinks[0]}
                }
                if(-not $uri){
                    Write-Log "[$($profile.Vendor)/$($profile.Family)] No package was selected: the portal exposed no ZIP for exact INF-to-device matching and no EXE/MSI URL bound to detected model '$($script:OemSupportModel)'. No generic model-ambiguous OEM installer will be downloaded or launched." 'WARN'
                    continue
                }
            }else{
                $uri=[string](@($matchedLinks)|Select-Object -First 1)
            }
            if(-not $uri){continue}
            $name=[IO.Path]::GetFileName(([uri]$uri).AbsolutePath)
            $safe=($profile.Vendor+' '+$profile.Family+' '+$name)-replace '[\\/:*?"<>|]','_'
            if($script:UPnPDevicesInstall){$versionTag=if([string]$meta.Version){([string]$meta.Version -replace '[^A-Za-z0-9._-]','_')}else{'unversioned'};$safe=('{0}-v{1}' -f $safe,$versionTag)}
            $dest=if($offlineQueuedPackage){[string]$offlineQueuedPackage.Path}else{Join-Path (Join-Path $root $profile.Vendor) $safe}
            $candidate=[pscustomobject]@{
                Title="$($profile.Vendor) $($profile.Family) manufacturer driver"
                Version=[string]$meta.Version
                ReleaseDate=$meta.ReleaseDate
                DownloadUrl=$uri
                HardwareIds=@(Get-DeviceHardwareIds -Device $device)
                Raw=$meta.Html
            }
            $oneTimeText="$($candidate.Title) $($device.Name) $($device.PNPDeviceID) $($candidate.DownloadUrl)"
            $oneTimeRecord=Get-OneTimeAppCacheRecord -Text $oneTimeText
            if($script:ForceReconcile -and $oneTimeRecord -and [bool]$oneTimeRecord.Installed -and -not $script:OverwriteExisting){
                Write-Log "[$($profile.Vendor)/$family] AppCache confirms this package was already installed; skipping its download and installer." 'OK'
                if($isSystemOemPortal){break};continue
            }
            # Use the one authoritative STAGE 06 inventory for version and hardware checks.
            $manufacturerGateDrivers=@($InstalledDrivers)
            $gate=Test-ManufacturerPackageAlreadySatisfied -Device $device -Candidate $candidate -InstalledDrivers $manufacturerGateDrivers
            $candidateComparable=Convert-ToComparableVersion ([string]$candidate.Version)
            if($script:UPnPDevicesInstall -and -not $candidateComparable){
                $matchingInstalled=@($manufacturerGateDrivers|Where-Object{([string]$_.DeviceID -ieq [string]$device.PNPDeviceID) -or ([string]$_.DeviceName -eq [string]$device.Name)})
                if($matchingInstalled.Count -gt 0){$gate=[pscustomobject]@{Satisfied=$true;Reason='Candidate version is unavailable and a matching driver is already installed; refusing an unverified update that could replace a newer driver.'}}
            }
            $forceReplayManufacturerGate=$false
            if($script:ForceOfflineInstall -and -not $script:DownloadAllContentMode -and $gate.Satisfied){
                $candidateDate=$null
                try{if([string]$candidate.ReleaseDate){$candidateDate=[datetime]$candidate.ReleaseDate}}catch{}
                $matchingInstalled=@($manufacturerGateDrivers|Where-Object{([string]$_.DeviceID -ieq [string]$device.PNPDeviceID) -or ([string]$_.DeviceName -eq [string]$device.Name)})
                foreach($installedDriver in $matchingInstalled){
                    $installedVersion=Convert-ToComparableVersion ([string]$installedDriver.DriverVersion)
                    $installedDate=$null
                    try{if([string]$installedDriver.DriverDate){$installedDate=[datetime]$installedDriver.DriverDate}}catch{}
                    if(($candidateComparable -and $installedVersion -and $installedVersion -gt $candidateComparable) -or ($candidateDate -and $installedDate -and $installedDate -gt $candidateDate)){$forceReplayManufacturerGate=$false;break}
                    if($candidateComparable -and $installedVersion -and $installedVersion -eq $candidateComparable){
                        $forceReplayManufacturerGate=$true
                    }elseif($candidateDate -and $installedDate -and $installedDate -eq $candidateDate){$forceReplayManufacturerGate=$true}
                }
                if($forceReplayManufacturerGate){$gate=[pscustomobject]@{Satisfied=$false;Reason='-Force permits an exact installed-version/date repair replay for this matching device.'};Write-Log "[$($profile.Vendor)/$family] -Force permits a same-version repair replay for '$($device.Name)' after the offline package was verified." 'WARN'}
            }
            if((Get-OneTimeAppCacheContext -Text $oneTimeText) -and $gate.Satisfied -and -not $forceReplayManufacturerGate){
                [void](Set-OneTimeAppCacheState -Text $oneTimeText -Installed)
                Write-Log "[$($profile.Vendor)/$family] The STAGE 06 driver baseline already satisfies this one-time package. Recording the AppCache completion flag and avoiding a repeat download/install." 'OK'
                if($isSystemOemPortal){break};continue
            }
            if($script:ForceReconcile){$gate=[pscustomobject]@{Satisfied=$false;Reason='Force reconciliation bypasses installed version/date suppression for this hardware-matched candidate.'}}
            Write-Log "  MANUFACTURER ASSOCIATION: Device='$($device.Name)' | PNP='$($device.PNPDeviceID)' | Family='$family' | Candidate='$name' | Version='$($candidate.Version)' | Date='$($candidate.ReleaseDate)' | AlreadySatisfied=$($gate.Satisfied)" 'INFO'

            # The manufacturer-driver archive is also a preservation store. Even when the
            # currently installed driver already satisfies the version/date test, retain the
            # official manufacturer package locally so the detected device has a reproducible
            # package in ASUS-G635LW-Installer-Content. Installation is skipped when satisfied.
            $pinnedPath=Get-OneTimeAppCachePath -Text $oneTimeText
            $cachedAppVersion=Convert-ToComparableVersion ([string]$oneTimeRecord.Version)
            $candidateAppVersion=Convert-ToComparableVersion ([string]$candidate.Version)
            $newerThanPinned=($script:UPnPDevicesInstall -and $cachedAppVersion -and $candidateAppVersion -and $candidateAppVersion -gt $cachedAppVersion)
            if($newerThanPinned){$pinnedPath=$null;Write-Log "[$($profile.Vendor)/$family] Candidate $($candidate.Version) is newer than pinned AppCache version $($oneTimeRecord.Version); preserving the old file and using a version-specific archive path." 'INFO'}
            if($pinnedPath){$dest=$pinnedPath;Write-Log "[$($profile.Vendor)/$family] Reusing the first AppCache-pinned driver package '$dest'." 'INFO'}
            elseif($oneTimeRecord -and [bool]$oneTimeRecord.Downloaded -and -not $newerThanPinned){
                $script:OneTimeAppCacheBlockingFailure=$true
                Write-Log "[$($profile.Vendor)/$family] AppCache records a prior package download but its file failed verification. No replacement or overwrite will occur." 'ERROR'
                if($isSystemOemPortal){break};continue
            }
            $existing=if($pinnedPath){$null}elseif($script:UPnPDevicesInstall){if(Test-Path -LiteralPath $dest){Get-Item -LiteralPath $dest}else{$null}}else{Find-ExistingContentFile -FileName ([IO.Path]::GetFileName($dest)) -PreferredPath $dest}
            if($pinnedPath){
                $ok=$true
                $pinnedRecord=Get-OneTimeAppCacheRecord -Text $oneTimeText
                Register-GlobalDownloadResult -Uri ([string]$pinnedRecord.SourceUri) -Destination $dest -Label "AppCache pinned $($profile.Vendor) $family driver" -Succeeded $true -ExpectedSHA256 ([string]$pinnedRecord.FileSHA256)
            }else{
            if($existing){
                if(([IO.Path]::GetFullPath($existing.FullName)) -ine ([IO.Path]::GetFullPath($dest))){
                    if(Get-OneTimeAppCacheContext -Text $oneTimeText){$dest=[string]$existing.FullName}
                    else{New-Item -ItemType Directory -Force -Path (Split-Path $dest -Parent)|Out-Null;Copy-Item -LiteralPath $existing.FullName -Destination $dest -Force}
                }
                Write-Log "  Manufacturer archive: reusing existing package '$($existing.FullName)' (no re-download)." 'OK'
                $ok=$true
            } else {
                if(Test-Path -LiteralPath (Join-Path $DownloadRoot 'ALL-CONTENT-DOWNLOAD-COMPLETE.json')){Write-Log "[$($profile.Vendor)/$($profile.Family)] INSTALLATION BLOCKED: manufacturer package was not present after the global download phase. No network download is permitted now." 'ERROR';$ok=$false}else{$ok=Invoke-FileDownloadWithProgress -Uri $uri -Destination $dest -Label "$($profile.Vendor) $($profile.Family) official driver-store package" -ExpectedSHA256 '' -Referer $downloadReferer}
            }
            }
            if($ok -and $script:UPnPDevicesInstall -and $script:DownloadAllContentMode){
                Save-PnPManufacturerQueueItem -Device $device -Profile $profile -Uri $uri -Metadata $meta -Path $dest
            }
            if($gate.Satisfied -and -not $forceReplayManufacturerGate){
                if($ok){Write-Log "  [ARCHIVE ONLY] Manufacturer package retained for '$($device.Name)'; installed driver is already satisfied, so no driver installer will be launched." 'OK'}
                if($isSystemOemPortal){break}
                continue
            }
            if(-not $ok){continue}
            Write-Log "  Manufacturer package persisted before installation: $dest" 'OK'
            if($script:DownloadAllContentMode){Write-Log "  DOWNLOAD-ONLY PREPARATION: '$($profile.Vendor) $($profile.Family)' is fully archived; driver/INF/setup execution is deferred." 'OK';if($isSystemOemPortal){break};continue}

            if($isSystemOemPortal -and "$($profile.Family) $name $($candidate.Title)" -match '(?i)\b(BIOS|UEFI|Firmware|EC Flash|Capsule)\b'){
                Write-Log "  OEM portal package '$name' appears to be BIOS/firmware content. It is archived but excluded from automatic installation." 'WARN'
                continue
            }
            if($isSystemOemPortal -and [IO.Path]::GetExtension($dest) -in @('.exe','.msi')){
                $signature=Test-SystemOemInstallerSignature -Path $dest
                if(-not $signature.Valid){
                    Write-Log "  OEM portal executable '$name' failed the required valid-signature/OEM-publisher check. It is retained for review and NOT executed." 'ERROR'
                    continue
                }
                Write-Log "  OEM portal executable signature verified: $($signature.Signer)." 'OK'
            }

            $installPath=$dest
            $installArgs=[string]$profile.Arguments
            $installMode='Auto'
            if([string]$profile.Vendor -match '(?i)^Dell'){$installMode='DellDup'}
            elseif([string]$profile.Vendor -eq 'HP'){$installMode='HpSoftpaq'}
            elseif($family -eq 'NVIDIA Graphics'){$installMode='NvidiaDriver'}
            elseif($family -eq 'Intel Wireless'){$installMode='IntelWireless'}
            elseif($family -eq 'AMD Graphics'){$installMode='AmdRadeon'}
            $oneTimeInstallSucceeded=$false
            if([IO.Path]::GetExtension($dest).ToLowerInvariant() -eq '.zip'){
                $extract=Join-Path $dest.Substring(0,$dest.Length-4) 'Extracted'
                try{
                    if(Test-Path $extract){Remove-Item $extract -Recurse -Force -ErrorAction SilentlyContinue}
                    Expand-Archive -LiteralPath $dest -DestinationPath $extract -Force -ErrorAction Stop
                    $infs=@(Get-ChildItem -LiteralPath $extract -Recurse -Filter '*.inf' -File -ErrorAction SilentlyContinue)
                    $matched=@()
                    foreach($inf in $infs){
                        if(Test-InfSupportsLiveDevice -InfPath $inf.FullName -Device $device){$matched+=$inf}
                    }
                    if($matched.Count -gt 0){
                        Write-Log "  INF hardware-ID association verified against $($matched.Count) extracted INF file(s) for '$($device.Name)'." 'OK'
                        foreach($inf in $matched){
                            if($script:PnPInstallBatchRebootRequired){break}
                            if(Test-PnPInstallCheckpointCompleted -Path $inf.FullName){Write-Log "  INF '$($inf.Name)' is already recorded in the ProgramData PnP checkpoint; duplicate pnputil execution suppressed." 'OK';$oneTimeInstallSucceeded=$true;continue}
                            Set-PnPInstallCheckpointCurrent -Status 'InstallingDriverINF' -Label "$($profile.Vendor) $($profile.Family)" -Path $inf.FullName -SourceArchivePath $dest -Version ([string]$candidate.Version)
                            $p=Start-Process -FilePath (Join-Path $env:SystemRoot 'System32\pnputil.exe') -ArgumentList @('/add-driver',"`"$($inf.FullName)`"","/install") -Wait -PassThru -NoNewWindow
                            Write-Log "  pnputil INF install result for $($inf.Name): $($p.ExitCode)" $(if($p.ExitCode -eq 0){'OK'}else{'WARN'})
                            if($p.ExitCode -eq 0){
                                $oneTimeInstallSucceeded=$true
                                $checkpointResult=Register-PnPInstallCompletion -Label "$($profile.Vendor) $($profile.Family) INF $($inf.Name)" -Path $inf.FullName -SourceArchivePath $dest -Version ([string]$candidate.Version) -ExitCode 0
                                if($checkpointResult.BatchRebootRequired){[void](Invoke-PnPBatchRestart)}
                            }
                        }
                        # The extracted package is also searched for the vendor's full setup
                        # program/MSI so the driver archive's associated services/utilities are
                        # not silently omitted. The INF association is the gate; only after that
                        # gate passes is an associated setup executable launched.
                        $setups=@(Get-ChildItem -LiteralPath $extract -Recurse -File -ErrorAction SilentlyContinue |
                            Where-Object {$_.Name -match '^(setup|install|installer)(\.(exe|msi))?$'} |
                            Sort-Object FullName)
                        foreach($setup in $setups|Select-Object -First 3){
                            try{
                                if($isSystemOemPortal -and "$($setup.Name) $($profile.Family)" -match '(?i)\b(BIOS|UEFI|Firmware|EC Flash|Capsule)\b'){
                                    Write-Log "  Skipping BIOS/firmware-looking bundled setup '$($setup.Name)'." 'WARN'
                                    continue
                                }
                                if($isSystemOemPortal -and $setup.Extension -in @('.exe','.msi')){
                                    $setupSignature=Test-SystemOemInstallerSignature -Path $setup.FullName
                                    if(-not $setupSignature.Valid){Write-Log "  Bundled OEM setup '$($setup.Name)' failed signature validation and will not be run." 'ERROR';continue}
                                    Write-Log "  Bundled OEM setup signature verified: $($setupSignature.Signer)." 'OK'
                                }
                                if($setup.Extension -ieq '.msi'){
                                    $sp=Invoke-UnattendedInstaller -Label "Associated vendor setup $($setup.Name)" -Path $setup.FullName -Mode 'MSI' -WorkingDirectory $setup.DirectoryName -SourceArchivePath $dest -Version ([string]$candidate.Version)
                                }else{
                                    $sp=Invoke-UnattendedInstaller -Label "Associated vendor setup $($setup.Name)" -Path $setup.FullName -Arguments $installArgs -Mode $installMode -WorkingDirectory $setup.DirectoryName -SourceArchivePath $dest -Version ([string]$candidate.Version)
                                }
                                Write-Log "  Associated vendor setup '$($setup.Name)' exit code $($sp.ExitCode)." $(if($sp.Installed){'OK'}else{'WARN'})
                                if($sp.Installed){$oneTimeInstallSucceeded=$true}
                            }catch{Write-Log "  Associated vendor setup '$($setup.Name)' failed: $($_.Exception.Message)" 'WARN'}
                        }
                    }else{
                        Write-Log '  ZIP contained no INF with a matching live PNP identifier; package was retained but not installed.' 'WARN'
                    }
                }catch{Write-Log "  Manufacturer ZIP extraction/INF association failed: $($_.Exception.Message)" 'WARN'}
            }else{
                if($family -like 'C-Media*'){
                    Write-Log "  C-Media safety gate: non-ZIP package '$name' has no inspectable INF association; retained in archive and NOT executed." 'WARN'
                    Register-PnPInstallFailure -Label "$($profile.Vendor) $family package" -Path $dest -Reason 'No inspectable INF association for non-ZIP driver package'
                    continue
                }
                try{
                    $p=Invoke-UnattendedInstaller -Label "Manufacturer $($profile.Vendor) $family package" -Path $installPath -Arguments $installArgs -Mode $installMode -WorkingDirectory (Split-Path $installPath -Parent) -SourceArchivePath $dest -Version ([string]$candidate.Version)
                    Write-Log "  Manufacturer full installer exit code: $($p.ExitCode)" $(if($p.Installed){'OK'}else{'WARN'})
                    if($p.Installed){$oneTimeInstallSucceeded=$true}
                }catch{Write-Log "  Manufacturer installer failed: $($_.Exception.Message)" 'WARN'}
            }
            $results.Add([pscustomobject]@{Device=$device.Name;Family=$family;Vendor=$vendor;Package=$dest;Version=$candidate.Version;ReleaseDate=$candidate.ReleaseDate})
            if($oneTimeInstallSucceeded){[void](Set-OneTimeAppCacheState -Text $oneTimeText -Path $dest -Uri $uri -Version ([string]$candidate.Version) -Downloaded -Installed)}
            # v33: retain the single STAGE 06 installed-driver baseline; no refresh after manufacturer installation.
            if($isSystemOemPortal -and $oneTimeInstallSucceeded){break}
        }
    }
    $results.ToArray()
}

function Test-InstalledSoftwareMatch {
    param([Parameter(Mandatory)]$InstalledSoftware,[Parameter(Mandatory)][string[]]$Patterns)
    foreach($sw in @($InstalledSoftware)){
        $blob="$($sw.DisplayName) $($sw.Publisher)"
        foreach($pat in $Patterns){if($blob -match $pat){return $true}}
    }
    return $false
}

function Install-DeviceAssociatedManufacturerUtilities {
    param(
        [Parameter(Mandatory)]$Devices,
        [Parameter(Mandatory)]$InstalledSoftware
    )
    Write-Log 'STAGE 07D - Device-associated manufacturer apps, utilities and tuning tools' 'STEP'
    $root=Join-Path $DownloadRoot '03 Device-Associated Manufacturer Apps Utilities and Tuning'
    New-Item -ItemType Directory -Force -Path $root|Out-Null
    $winget=Get-Command winget.exe -ErrorAction SilentlyContinue
    $done=@{}

    foreach($device in @($Devices)){
        $family=Get-DeviceComponentFamily -Device $device
        $vendor=Get-HardwareVendor -Device $device
        if(-not $family){continue}

        $jobs=@()
        switch($family){
            'NVIDIA Graphics' {
                $jobs+=@([pscustomobject]@{
                    Key='NVIDIA App';Label='NVIDIA App';Patterns=@('(?i)^NVIDIA App$','(?i)NVIDIA App')
                    Page='https://www.nvidia.com/en-us/software/nvidia-app/';LinkPatterns=@('(?i)nvidia.*app.*\.(exe|msi)')
                    Args='/S';Folder='NVIDIA App'
                })
            }
            'Intel Wireless' {
                # Intel Driver & Support Assistant is a manufacturer utility for Intel hardware.
                # It is downloaded only as an associated utility; it is not invoked to replace
                # the scripted driver-store ordering.
                $jobs+=@([pscustomobject]@{
                    Key='Intel Driver Support Assistant';Label='Intel Driver & Support Assistant'
                    Patterns=@('(?i)Intel.*Driver.*Support.*Assistant','(?i)Intel Driver & Support Assistant')
                    Page='https://www.intel.com/content/www/us/en/support/detect.html'
                    DirectUri='https://dsadata.intel.com/installer'
                    LinkPatterns=@('(?i)Intel.*Driver.*Support.*Assistant.*\.(exe|msi)')
                    Args='/S';Folder='Intel Driver & Support Assistant'
                })
            }
            'Realtek LAN' {
                $jobs+=@([pscustomobject]@{
                    Key='Realtek Ethernet Diagnostic';Label='Realtek Ethernet Diagnostic Program'
                    Patterns=@('(?i)Realtek.*Ethernet Diagnostic')
                    Page='https://www.realtek.com/Download/List?cate_id=585'
                    LinkPatterns=@('(?i)Ethernet.*Diagnostic.*\.exe','(?i)Diagnostic.*\.(exe|msi)')
                    Args='/s';Folder='Realtek Ethernet Diagnostic'
                })
            }
        }

        foreach($job in $jobs){
            if($done.ContainsKey($job.Key)){continue};$done[$job.Key]=$true
            $oneTimeText="$($job.Label) $($job.Key) $($job.Folder)"
            if((Test-OneTimeAppCacheInstalled -Text $oneTimeText) -and -not $script:OverwriteExisting -and -not $script:ForceOfflineInstall){
                Write-Log "[$($job.Label)] AppCache confirms successful installation for this hardware; skipping its download and installer replay." 'OK'
                continue
            }
            if($job.Key -eq 'NVIDIA App' -and (Test-InstalledSoftwareMatch -InstalledSoftware $InstalledSoftware -Patterns @($job.Patterns)) -and -not $script:OverwriteExisting -and -not $script:ForceOfflineInstall){
                [void](Set-OneTimeAppCacheState -Text $oneTimeText -Installed)
                Write-Log '[NVIDIA App] The STAGE 06 software baseline already contains this application. Recording its one-time AppCache flag and skipping another download.' 'OK'
                continue
            }
            if((Test-InstalledSoftwareMatch -InstalledSoftware $InstalledSoftware -Patterns @($job.Patterns)) -and -not $script:ForceReconcile -and -not $script:ForceOfflineInstall){
                Write-Log "[$vendor/$family] Associated utility '$($job.Label)' is already installed; no installer will be launched." 'OK'
                continue
            }

            Write-Log "[$vendor/$family] Associated utility selected for '$($device.Name)': $($job.Label) | Official source: $($job.Page)" 'STEP'
            $utilityQueueKey="$([string]$job.Key)|$([string]$device.PNPDeviceID)"
            $offlineUtilityPackage=$null
            if($script:UPnPDevicesInstall -and -not $script:DownloadAllContentMode){
                $checkpoint=Get-PnPInstallCheckpoint
                $savedUtility=@($checkpoint.ManufacturerUtilityPackages|Where-Object{[string]$_.Key -eq $utilityQueueKey -and [string]$_.DeviceId -ieq [string]$device.PNPDeviceID}|Select-Object -First 1)
                if($savedUtility.Count -gt 0){
                    $candidateUtility=$savedUtility[0]
                    try{
                        $savedUtilityHash=(Get-FileHash -LiteralPath ([string]$candidateUtility.Path) -Algorithm SHA256 -ErrorAction Stop).Hash.ToUpperInvariant()
                        if($savedUtilityHash -eq [string]$candidateUtility.SHA256 -and [string]$candidateUtility.URI){$offlineUtilityPackage=$candidateUtility}
                    }catch{}
                    if(-not $offlineUtilityPackage){Write-Log "[$($job.Label)] Saved ProgramData utility queue entry failed file/hash verification; live official source lookup will be required." 'WARN'}
                }
            }
            $uri=$null
            if($offlineUtilityPackage){
                $uri=[string]$offlineUtilityPackage.URI
                Write-Log "[$($job.Label)] Reusing the hash-verified ProgramData offline utility queue; no vendor-page or WinGet lookup is needed after reboot." 'OK'
            }elseif($job.PSObject.Properties['DirectUri'] -and [string]$job.DirectUri){
                $uri=[string]$job.DirectUri
                Write-Log "[$vendor/$family] Using the configured official vendor download endpoint: $uri" 'OK'
            }else{
                $links=@(Get-OfficialPageCandidateLinks -PageUrl $job.Page -LinkPatterns @($job.LinkPatterns))
                if($links.Count -eq 0 -and $winget){
                    # JavaScript-only vendor pages: use an exact, known vendor-publisher
                    # WinGet package as a secondary download source for supported utilities.
                    $wingetId=$null
                    switch($job.Key){
                        'NVIDIA App' {$wingetId='NVIDIA.NVIDIAApp'}
                        'Intel Driver Support Assistant' {$wingetId='Intel.IntelDriverAndSupportAssistant'}
                        'Logi Options+' {$wingetId='Logitech.OptionsPlus'}
                        'Logitech G HUB' {$wingetId='Logitech.GHUB'}
                        'Corsair iCUE' {$wingetId='Corsair.iCUE.4'}
                        'SteelSeries GG' {$wingetId='SteelSeries.GG'}
                    }
                    if($wingetId){
                        $wd=Join-Path (Join-Path $root $job.Folder) 'WinGet'
                        New-Item -ItemType Directory -Force -Path $wd|Out-Null
                        Write-Log "[$vendor/$family] Official vendor page exposed no direct file; downloading exact publisher package '$wingetId' through WinGet." 'INFO'
                        $wp=Invoke-OfflineAwareWinGetDownload -WingetPath $winget.Source -PackageId $wingetId -CacheDirectory $wd -Label $job.Label
                        if($wp.ExitCode -eq 0){
                            $candidateFile=if($wp.PrimaryFile -and (Test-Path -LiteralPath $wp.PrimaryFile)){Get-Item -LiteralPath $wp.PrimaryFile -ErrorAction SilentlyContinue}else{$null}
                            if($candidateFile){$uri=$candidateFile.FullName;Write-Log "[$vendor/$family] Publisher package downloaded locally: $uri" 'OK'}
                        }
                    }
                }
                if(-not $uri -and $links.Count -eq 0){
                    Write-Log "[$vendor/$family] No direct official installer link was exposed for '$($job.Label)'; the optional utility is skipped and no third-party source is used." 'INFO'
                    continue
                }
                if(-not $uri){$uri=$links|Select-Object -First 1}
            }
            $name=[IO.Path]::GetFileName(([uri]$uri).AbsolutePath)
            if(-not $name){$name=($job.Key -replace '[\\/:*?"<>|]','_')+'.exe'}
            $dest=if($offlineUtilityPackage){[string]$offlineUtilityPackage.Path}else{Join-Path (Join-Path $root $job.Folder) $name}
            if($script:ForceOfflineInstall){
                $installedUtilityRows=@($InstalledSoftware|Where-Object{
                    $utilityText="$($_.DisplayName) $($_.Publisher)"
                    @($job.Patterns|Where-Object{$utilityText -match $_}).Count -gt 0
                })
                if($installedUtilityRows.Count -gt 0){
                    $candidateUtilityVersion=Convert-ToComparableVersion (Get-ArchiveVersionToken -Text "$($job.Label) $dest $uri")
                    $unsafeUtilityVersion=$false
                    foreach($installedUtility in $installedUtilityRows){
                        $installedUtilityVersion=Convert-ToComparableVersion ([string]$installedUtility.DisplayVersion)
                        if(-not $candidateUtilityVersion -or -not $installedUtilityVersion -or $installedUtilityVersion -gt $candidateUtilityVersion){$unsafeUtilityVersion=$true;break}
                    }
                    if($unsafeUtilityVersion){Write-Log "[$($job.Label)] -Force will not replay this already-installed utility because its archived version cannot be proven equal/newer than every matching installed version. The file remains archived." 'WARN';continue}
                    Write-Log "[$($job.Label)] -Force version gate passed: archived utility version $candidateUtilityVersion is equal to or newer than all detected installed copies." 'WARN'
                }
            }
            $r=Invoke-OfficialDownloadAndInstall -Label $job.Label -Uri $uri -Destination $dest -Arguments $job.Args -Install
            if($script:DownloadAllContentMode){
                if($r.Downloaded -and $r.Path){Save-PnPDeviceUtilityQueueItem -Device $device -Job $job -Uri $uri -Path ([string]$r.Path)}
                Write-Log "[$($job.Label)] DOWNLOAD-ONLY PREPARATION complete; installation is deferred until every content source is archived." 'OK';continue
            }
            if($r.Installed){Write-Log "[$($job.Label)] Installed and associated with live device family '$family'." 'OK'}
            else{Write-Log "[$($job.Label)] Downloaded/retained for the live device family '$family'; automatic installation did not complete." 'WARN'}
        }
    }
    Write-Log 'Device-associated manufacturer app/utility/tuning-tool pass complete. No automatic overclock, undervolt, voltage, power-limit or fan-profile changes are applied.' 'OK'
}

function Test-IntelXTUInstalled {
    # Do not rely solely on our persistent marker. A marker proves that a previous
    # invocation completed an installer, not that XTU is still installed now.
    $uninstallRoots=@(
        'HKLM:\SOFTWARE\Microsoft\Windows\CurrentVersion\Uninstall\*',
        'HKLM:\SOFTWARE\WOW6432Node\Microsoft\Windows\CurrentVersion\Uninstall\*',
        'HKCU:\SOFTWARE\Microsoft\Windows\CurrentVersion\Uninstall\*'
    )
    foreach($root in $uninstallRoots){
        try{
            $hit=Get-ItemProperty -Path $root -ErrorAction SilentlyContinue | Where-Object {
                ([string]$_.DisplayName -match '(?i)Intel.*Extreme Tuning Utility|Intel XTU')
            } | Select-Object -First 1
            if($hit){ return $true }
        }catch{}
    }
    # Registry entries are the primary test. Keep a conservative filesystem fallback
    # for installations whose uninstaller registration is delayed or absent.
    foreach($root in @(
        (Join-Path ${env:ProgramFiles} 'Intel\Extreme Tuning Utility'),
        (Join-Path ${env:ProgramFiles(x86)} 'Intel\Extreme Tuning Utility'),
        (Join-Path ${env:ProgramFiles} 'Intel\Intel Extreme Tuning Utility'),
        (Join-Path ${env:ProgramFiles(x86)} 'Intel\Intel Extreme Tuning Utility')
    )){
        try{
            if($root -and (Test-Path -LiteralPath $root)){
                $exe=Get-ChildItem -LiteralPath $root -Recurse -File -ErrorAction SilentlyContinue |
                    Where-Object { ([string]$_.Name) -like '*XTU*.exe' } | Select-Object -First 1
                if($exe){ return $true }
            }
        }catch{}
    }
    return $false
}


function Invoke-CriticalManufacturerUtilityCheckpoint {
    param(
        [Parameter(Mandatory)]$Devices,
        [Parameter(Mandatory)]$AsusPackages
    )
    Write-Log 'STAGE 07E-RECOVERY - Critical Intel/HWiNFO/NVIDIA executable utility installers are being run before an ASUS package failure terminates this invocation.' 'STEP'
    Write-Log 'This recovery checkpoint does NOT advance the ASUS package sequence and does NOT perform hardware/driver/software re-detection. It only ensures the requested vendor executable installers are not skipped because the ASUS package phase stopped at an interactive gate.' 'INFO'

    $vendors=@($Devices | ForEach-Object { Get-HardwareVendor $_ } | Sort-Object -Unique)
    $cpu=(Get-CimInstance Win32_Processor | Select-Object -First 1)
    $cpuName=[string]$cpu.Name
    $root=Join-Path $DownloadRoot '02 Official Manufacturer Utilities'
    New-Item -ItemType Directory -Force -Path $root | Out-Null

    if($cpuName -match '(?i)275HX|285HX|265HX|255HX|245HX|235HX'){
        $ipfOk=Invoke-IntelIPFFrameworkInstall -AsusPackages $AsusPackages -Root $root
        if(-not $ipfOk){
            Write-Log '[Intel XTU] Recovery checkpoint deferred because the required IPF Framework installer did not complete unattended.' 'WARN'
        } else {
        $xtuOk=Invoke-IntelXTUUtilityInstall -AsusPackages $AsusPackages -Root $root -Label 'Intel XTU 10.0.1.235 (recovery checkpoint)'
        if(-not $xtuOk){Write-Log '[Intel XTU] Recovery checkpoint did not complete the XTU installation.' 'WARN'}
        }
    }

    # HWiNFO must also run from recovery so an ASUS package interactive failure cannot skip the
    # requested hardware/RAM utility. This does not alter the ASUS package sequence or re-detect hardware.
    $hwRecoveryRoot=Join-Path $root 'RAM Timing and Hardware Utilities'
    Install-HWiNFOCurrentStable -Root $hwRecoveryRoot | Out-Null

    if($vendors -contains 'NVIDIA'){
        $sdkItems = @(Get-NvidiaBroadcastSdkPackageSet)
        foreach($i in $sdkItems){
            $nRoot=Join-Path $root ("NVIDIA RTX {0} Series Broadcast" -f $i.Generation)
            $dir=Join-Path $nRoot $i.Folder
            $dest=Join-Path $dir $i.FileName
            $marker=Join-Path $dir 'INSTALL-COMPLETE.marker'
            New-Item -ItemType Directory -Force -Path $dir | Out-Null
            if((Test-Path -LiteralPath $marker) -and -not $script:OverwriteExisting){
                Write-Log "[$($i.Name)] Recovery checkpoint already completed on an earlier invocation." 'OK'
                continue
            }
            $r=Invoke-OfficialDownloadAndInstall -Label "$($i.Name) (recovery checkpoint)" -Uri $i.Uri -Destination $dest -Arguments '' -Install
            if($r.Installed){
                Set-Content -LiteralPath $marker -Value ("Completed $(Get-Date -Format o)") -Encoding UTF8
                Write-Log "[$($i.Name)] Recovery executable installer completed." 'OK'
            }else{
                Write-Log "[$($i.Name)] Recovery executable installer did not complete." 'WARN'
            }
        }
    }

    Write-Log 'STAGE 07E-RECOVERY complete. No ASUS package was advanced by this checkpoint.' 'OK'
}


function Get-AsusCompatibleIPFPackage {
    <#
      v68: The live G635LW ASUS catalog can omit the IPF entry even though the
      machine requires the Intel Innovation Platform Framework. Do not substitute
      Intel/third-party packages. Instead, query an ASUS catalog for a compatible
      Intel 800-series Arrow Lake platform and use the ASUS-hosted IPF package,
      still with the package's own ASUS SHA-256 and installer wizard.
    #>
    param([Parameter(Mandatory)][object[]]$PrimaryPackages)

    $direct=@($PrimaryPackages | Where-Object {
        "$($_.Category) $($_.Title) $($_.DownloadUrl) $($_.Raw | ConvertTo-Json -Depth 20 -Compress)" -match '(?i)Innovation Platform Framework|\bIPF\b'
    })
    if($direct.Count -gt 0){
        return [pscustomobject]@{Package=$direct | Sort-Object @{Expression={Get-PackageArchitectureRank -Package $_};Descending=$true}, @{Expression={Convert-ToComparableVersion ([string]$_.Version)};Descending=$true} | Select-Object -First 1; Source='Official ASUS G635LW catalog'}
    }

    # ASUS publishes the same Intel IPF driver family through compatible Intel 800-series
    # products. These are ASUS catalogs, not third-party mirrors. The first catalog that
    # exposes an IPF package wins; the package URL and SHA-256 are taken from that live
    # ASUS response rather than being hard-coded.
    $fallbackModels=@(
        [pscustomobject]@{Model='PRIME-Z890-P';Cpu='PRIME-Z890-P'},
        [pscustomobject]@{Model='PRO-WS-W880-ACE-SE';Cpu='PRO-WS-W880-ACE-SE'}
    )
    foreach($m in $fallbackModels){
        $urls=@(
            "https://rog.asus.com/support/webapi/product/GetPDDrivers?website=global&model=$([uri]::EscapeDataString($m.Model))&cpu=$([uri]::EscapeDataString($m.Cpu))&osid=52&systemCode=rog",
            "https://rog.asus.com/support/webapi/product/GetPDDrivers?website=global&model=$([uri]::EscapeDataString($m.Model))&cpu=$([uri]::EscapeDataString($m.Cpu))&osid=52&systemCode=rog&tag=1",
            "https://www.asus.com/support/api/product.asmx/GetPDDrivers?osid=52&website=global&model=$([uri]::EscapeDataString($m.Model))&cpu=$([uri]::EscapeDataString($m.Cpu))"
        )
        foreach($url in $urls){
            try{
                Write-Log "[Intel IPF] G635LW catalog omitted IPF; querying compatible official ASUS catalog '$($m.Model)' for the ASUS-hosted IPF package." 'INFO'
                $r=Invoke-WebRequest -Uri $url -UseBasicParsing -TimeoutSec 60 -Headers @{'User-Agent'='Mozilla/5.0 (Windows NT 10.0; Win64; x64) ROG-G635LW-Installer-v91';'Accept'='application/json,text/plain,*/*';'Referer'='https://rog.asus.com/support/'}
                if($r.StatusCode -ne 200 -or -not $r.Content){continue}
                $jt=$r.Content.Trim();if($jt -match '^\s*[^\(]+\((.*)\)\s*;?\s*$'){$jt=$Matches[1]}
                $json=$jt|ConvertFrom-Json
                $list=New-Object System.Collections.Generic.List[object]
                foreach($group in @($json.Result.Obj)){
                    $cat=[string]$group.Name
                    foreach($file in @($group.Files)){
                        $du=$null;try{$du=[string]$file.DownloadUrl.Global}catch{};if(-not $du){try{$du=[string]$file.DownloadUrl}catch{}}
                        if($du -and $du -match '^https?://'){
                            $list.Add([pscustomobject]@{Category=$cat;Title=[string]$file.Title;Version=([string]$file.Version).TrimStart('V');ReleaseDate=[string]$file.ReleaseDate;DownloadUrl=$du;SHA256=[string]$file.SHA256;Raw=$file;LocalPath='';DownloadStatus='Pending';InstallStatus='Pending'})
                        }
                    }
                }
                $hits=@($list | Where-Object { "$($_.Category) $($_.Title) $($_.DownloadUrl) $($_.Raw | ConvertTo-Json -Depth 20 -Compress)" -match '(?i)Innovation Platform Framework|\bIPF\b' })
                if($hits.Count -gt 0){
                    $pkg=$hits | Sort-Object @{Expression={Get-PackageArchitectureRank -Package $_};Descending=$true}, @{Expression={Convert-ToComparableVersion ([string]$_.Version)};Descending=$true} | Select-Object -First 1
                    Write-Log "[Intel IPF] ASUS compatible catalog '$($m.Model)' exposed official IPF package '$($pkg.Title)' version $($pkg.Version)." 'OK'
                    return [pscustomobject]@{Package=$pkg;Source="Official ASUS catalog: $($m.Model)"}
                }
            }catch{
                Write-Log "[Intel IPF] Compatible ASUS catalog '$($m.Model)' query failed: $($_.Exception.Message)" 'WARN'
            }
        }
    }
    return $null
}

function Invoke-IntelIPFFrameworkInstall {
    param(
        [Parameter(Mandatory)][object[]]$AsusPackages,
        [Parameter(Mandatory)][string]$Root
    )
    # v70: Dedicated IPF checkpoint. Prefer the G635LW ASUS catalog; when that live
    # catalog omits IPF, use a compatible official ASUS Intel-800-series catalog package.
    # The package remains ASUS-hosted and SHA-256 verified. Install only an MSI entry point
    # with Windows Installer restart suppression; otherwise retain the payload and block XTU.
    Write-Log 'INTEL IPF -> XTU DEPENDENCY GATE: starting the dedicated Intel Innovation Platform Framework installer checkpoint.' 'STEP'
    $resolved=Get-AsusCompatibleIPFPackage -PrimaryPackages @($AsusPackages)
    if($null -eq $resolved -or $null -eq $resolved.Package){
        Write-Log '[Intel IPF] No ASUS-hosted IPF package was exposed by the G635LW catalog or the compatible official ASUS fallback catalogs. XTU is blocked; no generic Intel or third-party package will be substituted.' 'ERROR'
        return $false
    }
    $pkg=$resolved.Package
    $source=[string]$resolved.Source
    $oneTimeText="$($pkg.Category) $($pkg.Title) $($pkg.Description) $($pkg.DownloadUrl)"
    $dir=Join-Path $Root 'Intel Innovation Platform Framework'
    New-Item -ItemType Directory -Force -Path $dir | Out-Null
    $leaf='';try{$leaf=[IO.Path]::GetFileName(([uri]$pkg.DownloadUrl).AbsolutePath)}catch{}
    if([string]::IsNullOrWhiteSpace($leaf)){$leaf=('ASUS-IPF-'+([string]$pkg.Version -replace '[^0-9A-Za-z._-]','_')+'.exe')}
    $dest=Join-Path $dir $leaf
    $marker=Join-Path $dir 'INSTALL-COMPLETE.marker'
    $rebootGateMarker=Join-Path $dir 'IPF-REBOOT-DEFERRED.json'
    if(Test-Path -LiteralPath $rebootGateMarker){
        try{
            $previousBoot=Get-Content -LiteralPath $rebootGateMarker -Raw|ConvertFrom-Json
            if([string]$previousBoot.BootMarker -eq [string](Get-BootMarker)){
                Write-Log '[Intel IPF] Installation was recorded and Intel requires a Windows restart before dependent XTU work. The system has not restarted yet; XTU remains deferred.' 'WARN'
                return $false
            }
            Remove-Item -LiteralPath $rebootGateMarker -Force -ErrorAction Stop
            Set-Content -LiteralPath $marker -Value ('Installed; restart observed ' + (Get-Date -Format o)) -Encoding UTF8
            Write-Log '[Intel IPF] A later Windows boot was detected after the deferred framework install; the XTU prerequisite is now eligible.' 'OK'
            return $true
        }catch{Write-Log "[Intel IPF] Could not validate the deferred-restart marker: $($_.Exception.Message). XTU remains blocked." 'ERROR';return $false}
    }
    $oneTimeRecord=Get-OneTimeAppCacheRecord -Text $oneTimeText
    if($oneTimeRecord -and [bool]$oneTimeRecord.Installed -and -not $script:OverwriteExisting){
        Write-Log '[Intel IPF] Hardware-scoped AppCache flag confirms the framework was installed once; satisfying the XTU prerequisite without another download or wizard.' 'OK'
        return $true
    }
    if((Test-Path -LiteralPath $marker) -and -not $script:OverwriteExisting){
        [void](Set-OneTimeAppCacheState -Text $oneTimeText -Path $dest -Uri ([string]$pkg.DownloadUrl) -Version ([string]$pkg.Version) -ExpectedSHA256 ([string]$pkg.SHA256) -Installed)
        Write-Log '[Intel IPF] Dedicated IPF checkpoint already completed; XTU dependency gate is satisfied.' 'OK'
        return $true
    }
    $pinnedPath=Get-OneTimeAppCachePath -Text $oneTimeText
    if($pinnedPath){$dest=$pinnedPath;Write-Log "[Intel IPF] Reusing the first downloaded framework package at $dest." 'INFO'}
    elseif($oneTimeRecord -and [bool]$oneTimeRecord.Downloaded){
        $script:OneTimeAppCacheBlockingFailure=$true
        Write-Log '[Intel IPF] AppCache records a previous download whose file is missing or changed. XTU remains blocked; no replacement download will occur.' 'ERROR'
        return $false
    }
    $ready=$false
    if(Test-Path -LiteralPath $dest){
        try {
            if([string]$pkg.SHA256 -match '^[A-Fa-f0-9]{64}$'){$ready=((Get-FileHash -LiteralPath $dest -Algorithm SHA256).Hash -ieq [string]$pkg.SHA256)}
            else {$ready=((Get-Item -LiteralPath $dest).Length -gt 0)}
        } catch {}
    }
    if(-not $ready){
        Write-Log "[Intel IPF] Downloading ASUS-hosted IPF package '$($pkg.Title)' $($pkg.Version) from $source before XTU." 'STEP'
        $ready=Invoke-FileDownloadWithProgress -Uri ([string]$pkg.DownloadUrl) -Destination $dest -Label "Intel Innovation Platform Framework $($pkg.Version)" -ExpectedSHA256 ([string]$pkg.SHA256)
    } else { Write-Log '[Intel IPF] Existing archived ASUS IPF package passed SHA-256/size verification.' 'OK' }
    if(-not $ready){Write-Log '[Intel IPF] ASUS package download/verification failed. XTU will not be launched.' 'ERROR';return $false}
    if($script:DownloadAllContentMode){Write-Log '[Intel IPF] DOWNLOAD-ONLY PREPARATION complete. Installation is deferred until every content source has finished downloading.' 'OK';return $true}
    try {
        $extract=Join-Path $dir 'Extracted'
        $inst=Get-InstallerFromPackage -PackagePath $dest -ExtractDirectory $extract
        if(-not $inst){Write-Log '[Intel IPF] The archived framework package exposes no MSI entry point with Windows Installer no-restart controls. It remains archived, and XTU remains blocked rather than opening an unattended wizard.' 'WARN';return $false}
        Write-Log "[Intel IPF] Launching the MSI with quiet mode and Windows Installer restart suppression: $($inst.Path) [$source]" 'STEP'
        $pr=Invoke-UnattendedInstaller -Label 'Intel Innovation Platform Framework' -Path $inst.Path -Arguments $inst.Arguments -Mode 'MSI' -WorkingDirectory $dir
        if(-not $pr.Installed){Write-Log "[Intel IPF] Framework was not confirmed as installed (exit $($pr.ExitCode)); XTU remains blocked." 'ERROR';return $false}
        $deferredState=@{BootMarker=(Get-BootMarker);InstalledAt=(Get-Date).ToString('o');Package=[string]$pkg.Title;Version=[string]$pkg.Version;Source=$source}
        $deferredState|ConvertTo-Json -Depth 5|Set-Content -LiteralPath $rebootGateMarker -Encoding UTF8
        [void](Set-OneTimeAppCacheState -Text $oneTimeText -Path $dest -Uri ([string]$pkg.DownloadUrl) -Version ([string]$pkg.Version) -ExpectedSHA256 ([string]$pkg.SHA256) -Downloaded -Installed)
        $script:UnattendedRebootPending=$true
        Write-Log '[Intel IPF] Framework installation completed without restarting Windows. Intel requires a restart before XTU can use the framework; XTU is deferred until a later run after Windows has booted again.' 'WARN'
        return $false
    } catch {Write-Log "[Intel IPF] ASUS installer launch failed: $($_.Exception.Message). XTU remains blocked." 'ERROR';return $false}
}

function Get-AsusCompatibleXTUPackage {
    <#
      v70: Resolve Intel XTU from the official ASUS Driver Store before using Intel's
      official fallback. The G635LW catalog is checked first. If it does not expose XTU,
      compatible official ASUS Intel-platform catalogs are queried dynamically.
      Old legacy ASUS XTU packages (for example 6.x packages from 2016-2019) are rejected
      because they are not appropriate as a current Windows 11 / Arrow Lake-HX package.
    #>
    param([Parameter(Mandatory)][object[]]$PrimaryPackages)

    $isXtu = { param($p)
        "$($p.Category) $($p.Title) $($p.Description) $($p.DownloadUrl)" -match '(?i)(Intel\s*)?(Extreme Tuning Utility|Intel XTU|\bXTU\b)'
    }
    $isCurrentEnough = { param($p)
        $d=[datetime]::MinValue
        [void][datetime]::TryParse([string]$p.ReleaseDate,[ref]$d)
        # ASUS-hosted XTU packages discovered for this purpose must be modern enough for
        # a current Windows 11 deployment. This deliberately rejects legacy 2016-2019 XTU.
        return ($d -ge [datetime]'2024-01-01')
    }

    $direct=@($PrimaryPackages | Where-Object { & $isXtu $_ })
    $directCurrent=@($direct | Where-Object { & $isCurrentEnough $_ })
    if($directCurrent.Count -gt 0){
        $pkg=$directCurrent | Sort-Object @{Expression={Convert-ToComparableVersion ([string]$_.Version)};Descending=$true}, @{Expression={([datetime]$_.ReleaseDate)};Descending=$true} | Select-Object -First 1
        return [pscustomobject]@{Package=$pkg;Source='Official ASUS G635LW catalog'}
    }
    if($direct.Count -gt 0){
        Write-Log "[Intel XTU] G635LW ASUS catalog exposed XTU candidate(s), but all were legacy/pre-2024 packages; they will NOT be used on this Windows 11 25H2 Arrow Lake-HX system." 'WARN'
    }

    $fallbackModels=@(
        [pscustomobject]@{Model='PRIME-Z890-P';Cpu='PRIME-Z890-P'},
        [pscustomobject]@{Model='ROG-MAXIMUS-Z890-HERO';Cpu='ROG-MAXIMUS-Z890-HERO'},
        [pscustomobject]@{Model='PRO-WS-W880-ACE-SE';Cpu='PRO-WS-W880-ACE-SE'}
    )
    foreach($m in $fallbackModels){
        $urls=@(
            "https://rog.asus.com/support/webapi/product/GetPDDrivers?website=global&model=$([uri]::EscapeDataString($m.Model))&cpu=$([uri]::EscapeDataString($m.Cpu))&osid=52&systemCode=rog",
            "https://www.asus.com/support/api/product.asmx/GetPDDrivers?osid=52&website=global&model=$([uri]::EscapeDataString($m.Model))&cpu=$([uri]::EscapeDataString($m.Cpu))"
        )
        foreach($url in $urls){
            try{
                Write-Log "[Intel XTU] G635LW catalog has no current XTU package; querying compatible official ASUS catalog '$($m.Model)' for an ASUS-hosted XTU package." 'INFO'
                $r=Invoke-WebRequest -Uri $url -UseBasicParsing -TimeoutSec 60 -Headers @{'User-Agent'='Mozilla/5.0 (Windows NT 10.0; Win64; x64) ROG-G635LW-Installer-v91';'Accept'='application/json,text/plain,*/*';'Referer'='https://www.asus.com/support/'}
                if($r.StatusCode -ne 200 -or -not $r.Content){continue}
                $jt=$r.Content.Trim(); if($jt -match '^\s*[^\(]+\((.*)\)\s*;?\s*$'){$jt=$Matches[1]}
                $json=$jt|ConvertFrom-Json
                $list=New-Object System.Collections.Generic.List[object]
                foreach($group in @($json.Result.Obj)){
                    $cat=[string]$group.Name
                    foreach($file in @($group.Files)){
                        $du=$null; try{$du=[string]$file.DownloadUrl.Global}catch{}; if(-not $du){try{$du=[string]$file.DownloadUrl}catch{}}
                        if($du -and $du -match '^https?://'){
                            $list.Add([pscustomobject]@{Category=$cat;Title=[string]$file.Title;Description=[string]$file.Description;Version=([string]$file.Version).TrimStart('V');ReleaseDate=[string]$file.ReleaseDate;DownloadUrl=$du;SHA256=[string]$file.SHA256;Raw=$file;LocalPath='';DownloadStatus='Pending';InstallStatus='Pending'})
                        }
                    }
                }
                $hits=@($list | Where-Object { & $isXtu $_ })
                $current=@($hits | Where-Object { & $isCurrentEnough $_ })
                if($current.Count -gt 0){
                    $pkg=$current | Sort-Object @{Expression={Convert-ToComparableVersion ([string]$_.Version)};Descending=$true}, @{Expression={([datetime]$_.ReleaseDate)};Descending=$true} | Select-Object -First 1
                    Write-Log "[Intel XTU] ASUS compatible catalog '$($m.Model)' exposed current official ASUS XTU package '$($pkg.Title)' version $($pkg.Version) released $($pkg.ReleaseDate)." 'OK'
                    return [pscustomobject]@{Package=$pkg;Source="Official ASUS catalog: $($m.Model)"}
                }
                if($hits.Count -gt 0){Write-Log "[Intel XTU] ASUS compatible catalog '$($m.Model)' exposed XTU, but only legacy/pre-2024 builds; none will be used." 'WARN'}
            }catch{
                Write-Log "[Intel XTU] Compatible ASUS catalog '$($m.Model)' query failed: $($_.Exception.Message)" 'WARN'
            }
        }
    }
    return $null
}

function Invoke-IntelXTUUtilityInstall {
    param(
        [Parameter(Mandatory)][object[]]$AsusPackages,
        [string]$Root,
        [string]$Label='Intel XTU 10.0.1.235'
    )

    # v83: make the XTU destination self-resolving. The v83 run reached the
    # correct archive directory but still passed an empty destination to the
    # download helper. The helper below also has its own fallback.
    $archiveRoot = [string]$script:DownloadRoot
    if([string]::IsNullOrWhiteSpace($archiveRoot)){ $archiveRoot = [string]$DownloadRoot }
    if([string]::IsNullOrWhiteSpace($archiveRoot)){ $archiveRoot = [string]$script:DownloadRoot }
    New-Item -ItemType Directory -Force -Path $archiveRoot -ErrorAction Stop | Out-Null

    $utilRoot = Join-Path $archiveRoot '02 Official Manufacturer Utilities'
    $dir = Join-Path $utilRoot 'Intel XTU'
    New-Item -ItemType Directory -Force -Path $dir -ErrorAction Stop | Out-Null
    $dir = (Get-Item -LiteralPath $dir -Force -ErrorAction Stop).FullName
    Write-Log ('[Intel XTU] Resolved XTU archive directory: ' + $dir) 'INFO'

    $marker = Join-Path $dir 'INSTALL-COMPLETE.marker'
    $oneTimeText="$Label Intel XTU"
    if((Test-OneTimeAppCacheInstalled -Text $oneTimeText) -and -not $script:OverwriteExisting){
        Write-Log '[Intel XTU] Hardware-scoped AppCache confirms successful installation; skipping another download and installer replay.' 'OK'
        return $true
    }
    if((Test-IntelXTUInstalled) -and -not $script:OverwriteExisting){
        if(-not (Test-Path -LiteralPath $marker)){
            Set-Content -LiteralPath $marker -Value ('Verified installed ' + (Get-Date -Format o)) -Encoding UTF8
        }
        [void](Set-OneTimeAppCacheState -Text $oneTimeText -Installed)
        Write-Log '[Intel XTU] XTU is already installed; no duplicate wizard launch.' 'OK'
        return $true
    }

    Write-Log '[Intel XTU] XTU is not installed; resolving an official ASUS-hosted package before using the official Intel fallback.' 'STEP'
    $asusResolution = Get-AsusCompatibleXTUPackage -PrimaryPackages @($AsusPackages)
    $asus = @()
    $asusSource = ''
    if($asusResolution){
        $asus = @($asusResolution.Package)
        $asusSource = [string]$asusResolution.Source
    }
    $priorOneTimeXtu=Get-OneTimeAppCacheRecord -Text $oneTimeText
    if($priorOneTimeXtu -and [bool]$priorOneTimeXtu.Downloaded -and (Test-OneTimeAppCacheArtifact -Record $priorOneTimeXtu) -and [string]$priorOneTimeXtu.SourceUri -match '(?i)(intel\.com|download\.intel|official Intel XTU)'){
        $asus=@()
        Write-Log '[Intel XTU] A previously downloaded Intel-signed fallback is pinned in AppCache; keeping that first package as the installation source.' 'INFO'
    }

    if($asus.Count -gt 0){
        $pkg = $asus[0]
        $leaf = ''
        try{ $leaf = [IO.Path]::GetFileName(([uri]$pkg.DownloadUrl).AbsolutePath) }catch{}
        if([string]::IsNullOrWhiteSpace($leaf)){
            $leaf = 'ASUS-XTU-' + (([string]$pkg.Version) -replace '[^0-9A-Za-z._-]','_') + '.exe'
        }
        $asusDest = Join-Path $dir $leaf
        $pinnedXtuPath=Get-OneTimeAppCachePath -Text $oneTimeText
        if($pinnedXtuPath){$asusDest=$pinnedXtuPath}
        Write-Log ('[Intel XTU] Using ASUS-hosted XTU package ' + [string]$pkg.Title + ' ' + [string]$pkg.Version + ' from ' + $asusSource + '.') 'OK'
        $ready = Invoke-FileDownloadWithProgress -Uri ([string]$pkg.DownloadUrl) -Destination $asusDest -Label ($Label + ' - ASUS catalog') -ExpectedSHA256 ([string]$pkg.SHA256)
        if(-not $ready){
            Write-Log '[Intel XTU] ASUS catalog package download/verification failed. XTU is not being substituted with an unverified package.' 'ERROR'
            return $false
        }
        if($script:DownloadAllContentMode){Write-Log '[Intel XTU] DOWNLOAD-ONLY PREPARATION complete for the ASUS-hosted package. Installation is deferred until the global download phase is complete.' 'OK';return $true}
        try{
            $extract = Join-Path $dir 'Extracted'
            $inst = Get-InstallerFromPackage -PackagePath $asusDest -ExtractDirectory $extract
            if(-not $inst){ throw 'The ASUS XTU archive did not expose an MSI or another installer with an approved silent/no-restart mode.' }
            Write-Log ('[Intel XTU] Launching the archived ASUS XTU MSI with quiet mode and Windows Installer restart suppression: ' + $inst.Path + ' [' + $asusSource + ']') 'STEP'
            $pr=Invoke-UnattendedInstaller -Label 'Intel XTU ASUS package' -Path $inst.Path -Arguments $inst.Arguments -Mode 'MSI' -WorkingDirectory $dir
            $code=$pr.ExitCode
            if(-not $pr.Installed){
                Write-Log ('[Intel XTU] ASUS package was not confirmed by the approved unattended installer path (exit ' + $code + ').') 'ERROR'
                return $false
            }
            if($code -eq 3010){$script:UnattendedRebootPending=$true;Write-Log '[Intel XTU] XTU reports that Windows must restart to finish setup. The script will not restart Windows.' 'WARN'}
            if(Test-IntelXTUInstalled){
                Set-Content -LiteralPath $marker -Value ('Completed and verified ' + (Get-Date -Format o)) -Encoding UTF8
                [void](Set-OneTimeAppCacheState -Text $oneTimeText -Path $asusDest -Uri ([string]$pkg.DownloadUrl) -Version ([string]$pkg.Version) -ExpectedSHA256 ([string]$pkg.SHA256) -Downloaded -Installed)
                Write-Log '[Intel XTU] ASUS XTU wizard completed and XTU was verified.' 'OK'
                return $true
            }
            Write-Log '[Intel XTU] ASUS XTU wizard completed but XTU could not be verified.' 'WARN'
            return $false
        }catch{
            Write-Log ('[Intel XTU] ASUS XTU installer launch failed: ' + $_.Exception.Message) 'ERROR'
            return $false
        }
    }

    Write-Log '[Intel XTU] No current compatible ASUS-hosted XTU package was exposed by the G635LW catalog or compatible official ASUS catalogs. Falling back to Intel official XTU.' 'INFO'

    $xtuFileName = 'XTUSetup_10.0.1.235.exe'
    $xtuDestination = [System.IO.Path]::Combine([string]$dir,$xtuFileName)
    $pinnedXtuPath=Get-OneTimeAppCachePath -Text $oneTimeText
    if($pinnedXtuPath){$xtuDestination=$pinnedXtuPath}
    Write-Log ('[Intel XTU] Intel fallback destination: ' + $xtuDestination) 'INFO'

    $xtuOk = Invoke-IntelXTUDownload -Destination ([string]$xtuDestination) -Label ($Label + ' - official Intel fallback')
    if(-not $xtuOk){ return $false }
    if($script:DownloadAllContentMode){Write-Log '[Intel XTU] DOWNLOAD-ONLY PREPARATION complete for the official Intel fallback. Installation is deferred until the global content-download phase is complete.' 'OK';return $true}

    try{
        if(-not (Test-Path -LiteralPath $xtuDestination -PathType Leaf)){
            throw ('Verified Intel XTU executable was not present at ' + $xtuDestination)
        }
        Write-Log '[Intel XTU] Checking the official Intel XTU executable for a verified silent/no-restart install mode.' 'STEP'
        $pr=Invoke-UnattendedInstaller -Label 'Intel XTU official package' -Path $xtuDestination -Arguments '' -Mode 'Auto' -WorkingDirectory $dir
        $code=$pr.ExitCode
        if(-not $pr.Installed){
            Write-Log ('[Intel XTU] The official Intel EXE remains archived because Intel does not publish a verified unattended/no-restart command line for this package; exit ' + $code + '.') 'WARN'
            return $false
        }
        if($code -eq 3010){$script:UnattendedRebootPending=$true;Write-Log '[Intel XTU] Intel XTU reports a restart requirement. The script will not restart Windows.' 'WARN'}
        if(Test-IntelXTUInstalled){
            Set-Content -LiteralPath $marker -Value ('Completed and verified ' + (Get-Date -Format o)) -Encoding UTF8
            [void](Set-OneTimeAppCacheState -Text $oneTimeText -Path $xtuDestination -Uri 'official Intel XTU installer' -Version $Label -Downloaded -Installed)
            Write-Log '[Intel XTU] Intel wizard completed and XTU was verified.' 'OK'
            return $true
        }
        Write-Log '[Intel XTU] Intel wizard completed but XTU could not be verified.' 'WARN'
        return $false
    }catch{
        Write-Log ('[Intel XTU] Intel XTU wizard launch failed: ' + $_.Exception.Message) 'ERROR'
        return $false
    }
}

function Test-IntelXTUExecutable {
    param([Parameter(Mandatory)][string]$Path)
    try {
        if(-not (Test-Path -LiteralPath $Path -PathType Leaf)){ return $false }
        $item=Get-Item -LiteralPath $Path -ErrorAction Stop
        if($item.Length -lt 10000000){ return $false }
        if($item.Name -notmatch '(?i)^XTUSetup_(\d+\.\d+\.\d+\.\d+)\.exe$'){ return $false }
        $candidateVersion=[version]$Matches[1]
        # Only the current 10.0.1 branch is accepted here. The older 7.14 branch
        # is deliberately excluded from the Arrow Lake-HX package path.
        if($candidateVersion -lt [version]'10.0.1.188' -or $candidateVersion.Major -ne 10){ return $false }
        $sig=Get-AuthenticodeSignature -LiteralPath $Path -ErrorAction Stop
        if($sig.Status -ne 'Valid' -or -not $sig.SignerCertificate){ return $false }
        $subject=[string]$sig.SignerCertificate.Subject
        if($subject -notmatch '(?i)(^|[,\s])CN=Intel(?:\(R\))? Corporation([,\s]|$)|CN=Intel Corporation'){ return $false }
        $vi=$item.VersionInfo
        $product=([string]$vi.ProductName + ' ' + [string]$vi.FileDescription)
        if($product -notmatch '(?i)Intel.*(Extreme Tuning Utility|XTU)|(Extreme Tuning Utility).*Intel'){ return $false }
        return $true
    } catch { return $false }
}

function Invoke-IntelXTUDownload {
    param(
        [string]$Destination,
        [Parameter(Mandatory)][string]$Label
    )

    # v90: version-aware manual-download recovery. Intel's CDN may return HTTP
    # 403 until its licence/cookie flow is completed in a browser. Do not retry
    # the same blocked endpoint and never wait forever for one obsolete filename.
    $fallbackRoot=[string]$script:DownloadRoot
    if([string]::IsNullOrWhiteSpace($fallbackRoot)){ $fallbackRoot=[string]$DownloadRoot }
    if([string]::IsNullOrWhiteSpace($fallbackRoot)){ $fallbackRoot=[string]$script:DownloadRoot }
    $fallbackDir=Join-Path (Join-Path $fallbackRoot '02 Official Manufacturer Utilities') 'Intel XTU'
    New-Item -ItemType Directory -Force -Path $fallbackDir -ErrorAction Stop | Out-Null
    if([string]::IsNullOrWhiteSpace([string]$Destination)){
        $Destination=Join-Path $fallbackDir 'XTUSetup_10.0.1.235.exe'
    } else { $Destination=[System.IO.Path]::GetFullPath([string]$Destination) }
    $parent=Split-Path -Path $Destination -Parent
    New-Item -ItemType Directory -Force -Path $parent -ErrorAction Stop | Out-Null
    Write-Log ('['+$Label+'] XTU destination: '+$Destination) 'INFO'
    $oneTimeText="$Label Intel XTU"
    $oneTimeRecord=Get-OneTimeAppCacheRecord -Text $oneTimeText
    if($oneTimeRecord -and [bool]$oneTimeRecord.Downloaded){
        if((Test-OneTimeAppCacheArtifact -Record $oneTimeRecord) -and (Test-IntelXTUExecutable -Path ([string]$oneTimeRecord.FilePath))){
            $Destination=[string]$oneTimeRecord.FilePath
            Write-Log ('['+$Label+'] Reusing the first AppCache-pinned Intel-signed XTU installer: '+$Destination) 'OK'
            return $true
        }
        $script:OneTimeAppCacheBlockingFailure=$true
        Write-Log ('['+$Label+'] AppCache records an XTU download but its pinned installer is missing or failed signature/version verification. No replacement download will occur.') 'ERROR'
        return $false
    }
    if($script:OneTimeAppCacheReadError -and (Get-OneTimeAppCacheContext -Text $oneTimeText)){$script:OneTimeAppCacheBlockingFailure=$true;Write-Log ('['+$Label+'] AppCache is unreadable; blocking a second XTU download.') 'ERROR';return $false}

    $roots=@(
        (Join-Path $env:USERPROFILE 'Downloads'),
        (Join-Path $env:USERPROFILE 'Desktop'),
        $fallbackDir,
        (Join-Path $fallbackRoot '02 Official Manufacturer Utilities')
    )
    $roots=@($roots | Where-Object { $_ -and (Test-Path -LiteralPath $_ -PathType Container) } | Select-Object -Unique)
    $deferredMarker=Join-Path $fallbackDir 'XTU-DEFERRED.marker'
    if(Test-Path -LiteralPath $deferredMarker -PathType Leaf){
        $newCandidate=$false
        foreach($root in $roots){
            try{
                $found=@(Get-ChildItem -LiteralPath $root -File -Filter 'XTUSetup_*.exe' -Recurse -ErrorAction SilentlyContinue)
                foreach($f in $found){if(Test-IntelXTUExecutable -Path $f.FullName){$newCandidate=$true;break}}
            }catch{}
            if($newCandidate){break}
        }
        if(-not $newCandidate){Write-Log ('['+$Label+'] Previous XTU attempt was deferred. No newly available Intel-signed 10.0.1.x installer was found; skipping another browser prompt and continuing.') 'WARN';return $false}
        Remove-Item -LiteralPath $deferredMarker -Force -ErrorAction SilentlyContinue
    }

    # Reuse a previously staged executable only after publisher, signature,
    # package version, and product metadata all pass validation.
    if(Test-IntelXTUExecutable -Path $Destination){
        [void](Set-OneTimeAppCacheState -Text $oneTimeText -Path $Destination -Uri $intelPage -Version ([string](Get-OfflineArchiveFileVersion -Path $Destination)) -Downloaded)
        Write-Log ('['+$Label+'] Existing staged Intel-signed XTU installer passed signature and version validation.') 'OK'
        return $true
    }

    $intelPage='https://www.intel.com/content/www/us/en/download/17881/intel-extreme-tuning-utility-intel-xtu.html?product=122139'
    $candidates=@()
    foreach($root in $roots){
        try{$candidates += @(Get-ChildItem -LiteralPath $root -File -Filter 'XTUSetup_*.exe' -Recurse -ErrorAction SilentlyContinue)}catch{}
    }
    $valid=$null
    foreach($candidate in @($candidates|Sort-Object FullName -Unique)){
        if(Test-IntelXTUExecutable -Path $candidate.FullName){$valid=$candidate;break}
    }
    if($valid){
        try{
            if([string]::Compare([IO.Path]::GetFullPath($valid.FullName),[IO.Path]::GetFullPath($Destination),$true) -ne 0){Copy-Item -LiteralPath $valid.FullName -Destination $Destination -Force -ErrorAction Stop}
            if(Test-IntelXTUExecutable -Path $Destination){
                [void](Set-OneTimeAppCacheState -Text $oneTimeText -Path $Destination -Uri $intelPage -Version ([string]$valid.VersionInfo.FileVersion) -Downloaded)
                Write-Log ('['+$Label+'] Accepted Intel-signed XTU '+$valid.VersionInfo.FileVersion+' from '+$valid.FullName+'.') 'OK'
                return $true
            }
            throw 'Staged XTU failed post-copy signature/version validation.'
        }catch{Write-Log ('['+$Label+'] Candidate staging failed: '+$_.Exception.Message) 'WARN'}
    }

    try{Set-Content -LiteralPath $deferredMarker -Value ('Deferred '+(Get-Date -Format o)) -Encoding UTF8 -Force -ErrorAction Stop}catch{}
    Write-Log ('['+$Label+'] No valid Intel-signed XTU 10.0.1.x installer was available locally. No browser or interactive download prompt was opened; XTU remains deferred.') 'WARN'
    return $false
}

function Get-HWiNFOLatestStableInfoGlobal {
    try{
        $page=(Invoke-WebRequest -Uri 'https://www.hwinfo.com/download/' -UseBasicParsing -TimeoutSec 60 -Headers @{'User-Agent'='Mozilla/5.0 (Windows NT 10.0; Win64; x64) ROG-G635LW-Installer-v64'}).Content
        # Current official page exposes stable installer as Version 8.52 and the vendor's
        # deterministic installer filename is hwi64_852.exe. Ignore the beta listing.
        $vm=[regex]::Match([string]$page,'(?i)(?:Version|\\{Version)\\s*([0-9]+\\.[0-9]+)')
        if(-not $vm.Success){throw 'Official HWiNFO page did not expose a stable installer version.'}
        $ver=$vm.Groups[1].Value;$digits=($ver -replace '[^0-9]','')
        if(-not $digits){throw 'Could not derive HWiNFO installer filename.'}
        [pscustomobject]@{Version=$ver;Digits=$digits;Uri="https://www.hwinfo.com/files/hwi64_${digits}.exe"}
    }catch{Write-Log "[HWiNFO] Official stable-version page was unavailable; trying the configured official WinGet fallback: $($_.Exception.Message)" 'INFO';return $null}
}

function Get-HWiNFOInstalledVersionGlobal {
    $versions=@()
    foreach($root in @('HKLM:\SOFTWARE\Microsoft\Windows\CurrentVersion\Uninstall\*','HKLM:\SOFTWARE\WOW6432Node\Microsoft\Windows\CurrentVersion\Uninstall\*','HKCU:\SOFTWARE\Microsoft\Windows\CurrentVersion\Uninstall\*')){
        try{$versions += @(Get-ItemProperty -Path $root -ErrorAction SilentlyContinue | Where-Object {[string]$_.DisplayName -match '(?i)^HWiNFO64(?: Pro)?(?: Installer)?$|^HWiNFO(?:64)?(?: Pro)?$'} | ForEach-Object {[string]$_.DisplayVersion})}catch{}
    }
    foreach($root in @((Join-Path ${env:ProgramFiles} 'HWiNFO64'),(Join-Path ${env:ProgramFiles(x86)} 'HWiNFO64'),(Join-Path ${env:ProgramFiles} 'HWiNFO'),(Join-Path ${env:ProgramFiles(x86)} 'HWiNFO'))){
        try{if(Test-Path -LiteralPath $root){Get-ChildItem -LiteralPath $root -Recurse -File -ErrorAction SilentlyContinue | Where-Object {$_.Name -match '(?i)^HWiNFO64.*\.exe$'} | ForEach-Object {if($_.VersionInfo.ProductVersion){$versions += [string]$_.VersionInfo.ProductVersion}}}}catch{}
    }
    $parsed=@($versions|ForEach-Object{try{[version](($_ -replace '[^0-9\.]','').Trim('.'))}catch{}}|Where-Object{$_}|Sort-Object -Descending)
    if($parsed.Count){return $parsed[0]};return $null
}

function Install-HWiNFOCurrentStable {
    param([Parameter(Mandatory)][string]$Root)
    $info=Get-HWiNFOLatestStableInfoGlobal
    if(-not $info){
        $winget=Get-Command winget.exe -ErrorAction SilentlyContinue
        if($winget){
            if($script:DownloadAllContentMode){
                $wd=Join-Path $Root 'HWiNFO WinGet Download';New-Item -ItemType Directory -Force -Path $wd|Out-Null
                $wp=Invoke-OfflineAwareWinGetDownload -WingetPath $winget.Source -PackageId 'REALiX.HWiNFO' -CacheDirectory $wd -Label 'HWiNFO64'
                if($wp.ExitCode -eq 0){Write-Log '[HWiNFO] WinGet fallback payload downloaded only; installation is deferred.' 'OK';return $true}
            } else {
                $local=@(Get-ChildItem -LiteralPath (Join-Path $Root 'HWiNFO WinGet Download') -Recurse -File -ErrorAction SilentlyContinue | Where-Object {$_.Extension -in '.exe','.msi'} | Select-Object -First 1)
                if((Test-Path -LiteralPath (Join-Path $DownloadRoot 'ALL-CONTENT-DOWNLOAD-COMPLETE.json')) -and $local.Count -gt 0){
                    $lp=$local[0].FullName;Write-Log "[HWiNFO] Checking the previously downloaded local WinGet publisher payload $lp for an approved silent/no-restart mode." 'STEP';$hp=Invoke-UnattendedInstaller -Label 'HWiNFO local WinGet fallback' -Path $lp -Arguments '/VERYSILENT /SUPPRESSMSGBOXES /NORESTART' -Mode 'InnoSetup';if($hp.Installed){Write-Log '[HWiNFO] Local downloaded fallback installer completed.' 'OK';return $true}
                }
                if(Test-Path -LiteralPath (Join-Path $DownloadRoot 'ALL-CONTENT-DOWNLOAD-COMPLETE.json')){Write-Log '[HWiNFO] No local fallback installer was available after the global download phase; network installation is prohibited.' 'ERROR';return $false}
                Write-Log '[HWiNFO] WinGet may launch a package-specific installer whose no-restart behavior is not verified; the HWiNFO fallback remains archived and is not installed.' 'WARN'
            }
            Write-Log '[HWiNFO] Configured official WinGet fallback did not complete successfully.' 'WARN'
        } else {
            Write-Log '[HWiNFO] Official page was unavailable and WinGet is not installed; HWiNFO could not be staged.' 'WARN'
        }
        return $false
    }
    $dir=Join-Path $Root ("HWiNFO64 $($info.Version)");$dest=Join-Path $dir ("hwi64_$($info.Digits).exe");New-Item -ItemType Directory -Force -Path $dir|Out-Null
    $installed=Get-HWiNFOInstalledVersionGlobal;$target=[version]$info.Version
    if($installed -and $installed -ge $target -and -not $script:OverwriteExisting){Write-Log "[HWiNFO] HWiNFO64 $installed is already installed and meets/exceeds stable $($info.Version)." 'OK';return $true}
    $r=Invoke-OfficialDownloadAndInstall -Label "HWiNFO64 $($info.Version) (memory timings/telemetry)" -Uri $info.Uri -Destination $dest -Arguments '/VERYSILENT /SUPPRESSMSGBOXES /NORESTART' -Install
    $after=Get-HWiNFOInstalledVersionGlobal
    if($after -and $after -ge $target){Write-Log "[HWiNFO] Verified installed version $after after official installer." 'OK';return $true}
    Write-Log "[HWiNFO] Official installer did not produce a verified $($info.Version) installation." 'WARN';return $false
}

function Install-OfficialManufacturerFallbacks {
    param([Parameter(Mandatory)]$Devices,[Parameter(Mandatory)]$AsusPackages,[Parameter(Mandatory)]$InstalledDrivers,[object[]]$InstalledSoftware=@())
    Write-Log 'STAGE 07E - Mapped official manufacturer fallbacks and supported hardware-associated utilities' 'STEP'
    Write-Log 'This utility path is best-effort on Windows 11. CPU/GPU-specific software is gated by detected hardware support, ASUS software is restricted to ASUS systems, and available system-OEM routes depend on the manufacturer portal and detected model.' 'INFO'
    $utilRoot=Join-Path $DownloadRoot '02 Official Manufacturer Utilities';New-Item -ItemType Directory -Force -Path $utilRoot|Out-Null
    $allVendors=@($Devices|ForEach-Object{Get-HardwareVendor $_}|Sort-Object -Unique);$winget=Get-Command winget.exe -ErrorAction SilentlyContinue
    $hasIntel=(@($allVendors|Where-Object { [string]$_ -match '(?i)^Intel$' }).Count -gt 0)
    $hasNvidia=(@($allVendors|Where-Object { [string]$_ -match '(?i)^NVIDIA$' }).Count -gt 0)
    Write-Log "Manufacturer fallback vendor flags: Intel=$hasIntel; NVIDIA=$hasNvidia; vendors=$([string]::Join(', ',[string[]]$allVendors))" 'INFO'

    # Intel XTU: current official Intel page lists 10.0.1.188 for Windows 11 25H2.
    # Detect the CPU independently of the vendor-list classification so XTU cannot be skipped
    # merely because the PnP vendor aggregation did not contain the exact string 'Intel'.
    $cpu=(Get-CimInstance Win32_Processor|Select-Object -First 1);$cpuName=[string]$cpu.Name
    if($hasIntel -or ($cpuName -match '(?i)275HX|285HX|265HX|255HX|245HX|235HX')){
        if($cpuName -match '(?i)Core\(TM\)? Ultra 9 275HX|Core Ultra 9 275HX|275HX'){
            Write-Log "[Intel] Detected Intel Core Ultra 9 275HX. ASUS platform/CPU-support packages were explicitly prioritized before this manufacturer-utility stage so XTU sees the OEM platform stack first." 'OK'
            # v33: use ONLY the STAGE 06 baseline for Intel platform/graphics identification.
            # The ASUS package phase has already completed before this function is entered, and
            # its dependency ordering installs the complete ArrowLake-HX Intel Graphics package
            # before this XTU stage. Do not query Win32_PnPSignedDriver again here.
            $baselineIntel=@($InstalledDrivers | Where-Object {
                ([string]$_.DeviceID -match '(?i)VEN_8086') -or
                ([string]$_.DeviceName -match '(?i)Intel')
            })
            if($baselineIntel.Count -gt 0){
                Write-Log "[Intel] STAGE 06 baseline contains $($baselineIntel.Count) Intel signed-driver entries. No second installed-driver query will be performed." 'OK'
            }else{
                Write-Log '[Intel] STAGE 06 baseline contains no Intel signed-driver entries. The ASUS package phase remains authoritative for the required platform/graphics installation order; no second inventory query will be performed.' 'WARN'
            }
        }
        if($cpuName -match '(?i)275HX|285HX|265HX|255HX|245HX|235HX'){
            # Intel IPF is a hard prerequisite for the requested XTU workflow.
            # v62 makes the ASUS G635LW Innovation Platform Framework package a first-class
            # dependency and sorts it before this XTU utility stage. Intel's XTU release notes
            # document IPF as a required driver for XTU 10.x on supported Arrow Lake systems.
            # Intel's current official download page lists XTU 10.0.1.188 for
            # Windows 11 25H2. Intel publishes the executable filename and SHA-256;
            # the official Intel download page and a hardened direct-CDN recovery path are used.
            # If Intel requires license acceptance, the script opens Intel's official page and
            # waits for the exact signed installer to appear in Downloads before proceeding.
            # HARD ORDER: IPF is downloaded and run immediately before XTU.
            # If IPF cannot complete, XTU is intentionally not launched.
            $ipfOk=Invoke-IntelIPFFrameworkInstall -AsusPackages $AsusPackages -Root $utilRoot
            if(-not $ipfOk){
                Write-Log '[Intel] IPF prerequisite did not complete; Intel XTU utility is deferred because this system package does not expose a verified unattended/no-restart command.' 'WARN'
                return
            }
            Write-Log '[Intel XTU] IPF dependency gate passed. Beginning the XTU package checkpoint immediately; ASUS catalog package is preferred, with official Intel fallback only when ASUS does not publish XTU for G635LW.' 'STEP'
            $xtuOk=Invoke-IntelXTUUtilityInstall -AsusPackages $AsusPackages -Label 'Intel XTU 10.0.1.235'
            if(-not $xtuOk){Write-Log '[Intel XTU] XTU installation checkpoint did not complete successfully. The completion marker was not created; the next invocation will retry.' 'WARN'}
        }else{Write-Log "Intel XTU not auto-installed because CPU '$cpuName' was not positively matched to Intel's current XTU support family." 'INFO'}
    }

    # RAM timing/diagnostic utilities. CPU-Z exposes memory timings/SPD and HWiNFO exposes
    # detailed memory/controller telemetry. They are installed silently only after their
    # complete installers have been downloaded to the user's archive.
    $ramRoot=Join-Path $utilRoot 'RAM Timing and Hardware Utilities';New-Item -ItemType Directory -Force -Path $ramRoot|Out-Null
    $cpuzUri='https://download.cpuid.com/cpu-z/cpu-z_3.01-en.exe';$cpuzDest=Join-Path $ramRoot 'CPU-Z 3.01\cpu-z_3.01-en.exe';New-Item -ItemType Directory -Force -Path (Split-Path $cpuzDest -Parent)|Out-Null
    Invoke-OfficialDownloadAndInstall -Label 'CPUID CPU-Z 3.01 (RAM timings/SPD)' -Uri $cpuzUri -Destination $cpuzDest -SHA256 '' -Arguments '/VERYSILENT /SUPPRESSMSGBOXES /NORESTART' -Install|Out-Null
    $ramRoot=Join-Path $utilRoot 'RAM Timing and Hardware Utilities';New-Item -ItemType Directory -Force -Path $ramRoot|Out-Null
    Install-HWiNFOCurrentStable -Root $ramRoot | Out-Null

    # NVIDIA Broadcast application and GPU-generation-matched official SDK redistributables.
    # NVIDIA's official resource page provides separate AR, Audio Effects, and Video Effects packages
    # for RTX 20/30/40/50 families; select only the detected adapter generation. The SDK redistributables are downloaded/extracted; NVIDIA says
    # they are intended for applications that integrate the SDK, so the script does not force-install
    # DLLs that are not standalone end-user installers.
    if($hasNvidia){
        $sdkItems = @(Get-NvidiaBroadcastSdkPackageSet)
        $gpuGeneration = if($sdkItems.Count -gt 0){[string]$sdkItems[0].Generation}else{'Unknown'}
        $nRoot=Join-Path $utilRoot ("NVIDIA RTX {0} Series Broadcast" -f $gpuGeneration);New-Item -ItemType Directory -Force -Path $nRoot|Out-Null
        $broadcastOneTimeText='NVIDIA Broadcast'
        if((Test-OneTimeAppCacheInstalled -Text $broadcastOneTimeText) -and -not $script:OverwriteExisting){
            Write-Log '[NVIDIA Broadcast] AppCache confirms successful installation for this GPU; skipping page lookup, download and installer replay.' 'OK'
        }elseif((Test-InstalledSoftwareMatch -InstalledSoftware $InstalledSoftware -Patterns @('(?i)NVIDIA.*Broadcast')) -and -not $script:OverwriteExisting){
            [void](Set-OneTimeAppCacheState -Text $broadcastOneTimeText -Installed)
            Write-Log '[NVIDIA Broadcast] The STAGE 06 software baseline already contains the application. Recording its one-time AppCache flag; no download is needed.' 'OK'
        }else{
            $broadcastPage='https://www.nvidia.com/en-au/geforce/broadcasting/broadcast-app/'
            try{
                $html=(Invoke-WebRequest -Uri $broadcastPage -UseBasicParsing -TimeoutSec 60 -Headers @{'User-Agent'='Mozilla/5.0 (Windows NT 10.0; Win64; x64) ROG-G635LW-Installer-v64'}).Content
                $links=[regex]::Matches([string]$html,'https?://[^"''\s<>]+')|ForEach-Object{$_.Value}|Where-Object{$_ -match '(?i)(NVIDIA.?Broadcast|broadcast).*(\.exe|download)'}|Select-Object -First 10
                $bUri=$links|Where-Object{$_ -match '(?i)\.exe'}|Select-Object -First 1
                if($bUri){
                    $bDest=Join-Path $nRoot 'NVIDIA Broadcast\NVIDIA-Broadcast.exe'
                    New-Item -ItemType Directory -Force -Path (Split-Path $bDest -Parent)|Out-Null
                    Invoke-OfficialDownloadAndInstall -Label 'NVIDIA Broadcast' -Uri $bUri -Destination $bDest -Arguments '/S' -Install|Out-Null
                }else{
                    Write-Log 'NVIDIA Broadcast direct installer URL was not exposed in the official page HTML; using WinGet publisher package as fallback.' 'INFO'
                    if($winget){
                        $bd=Join-Path $nRoot 'NVIDIA Broadcast'
                        New-Item -ItemType Directory -Force -Path $bd|Out-Null
                        $broadcastPackage=Invoke-OfflineAwareWinGetDownload -WingetPath $winget.Source -PackageId 'Nvidia.Broadcast' -CacheDirectory $bd -Label 'NVIDIA Broadcast'
                        if($broadcastPackage.ExitCode -eq 0 -and $broadcastPackage.PrimaryFile -and (Test-Path -LiteralPath $broadcastPackage.PrimaryFile -PathType Leaf)){
                            $broadcastPath=[string]$broadcastPackage.PrimaryFile
                            $broadcastInstall=Invoke-OfficialDownloadAndInstall -Label 'NVIDIA Broadcast' -Uri $broadcastPath -Destination $broadcastPath -Arguments '/S' -Install
                            if($broadcastInstall.Installed){Write-Log '[NVIDIA Broadcast] WinGet fallback package was installed once and recorded in AppCache.' 'OK'}
                        }
                    }
                }
            }catch{Write-Log "NVIDIA Broadcast page lookup failed: $($_.Exception.Message)" 'WARN'}
        }

        # NVIDIA Broadcast SDK redistributables are selected from NVIDIA's official
        # resource page based on the detected RTX generation (20/30/40/50). A package
        # from another generation is never used as a fallback.
        foreach($item in $sdkItems){
            $dest=Join-Path (Join-Path $nRoot $item.Folder) $item.FileName
            $marker=Join-Path (Split-Path $dest -Parent) 'INSTALL-COMPLETE.marker'
            New-Item -ItemType Directory -Force -Path (Split-Path $dest -Parent)|Out-Null
            $sdkOneTimeText=[string]$item.Name
            if((Test-OneTimeAppCacheInstalled -Text $sdkOneTimeText) -and -not $script:OverwriteExisting){
                Write-Log "[$($item.Name)] AppCache confirms this GPU-generation package was installed once; no repeat download or installer launch." 'OK'
                continue
            }
            if((Test-Path -LiteralPath $marker) -and -not $script:OverwriteExisting){
                [void](Set-OneTimeAppCacheState -Text $sdkOneTimeText -Path $dest -Installed)
                Write-Log "[$($item.Name)] Persistent completion marker found; official NVIDIA executable installer already completed. No duplicate installer launch." 'OK'
                continue
            }

            if($script:DownloadAllContentMode){
                Write-Log "[$($item.Name)] Downloading/retaining the official NVIDIA RTX $($item.Generation) SDK package; execution is deferred until global download reconciliation passes." 'STEP'
            }else{
                Write-Log "[$($item.Name)] Downloading/retaining the official NVIDIA RTX $($item.Generation) executable installer and launching it now." 'STEP'
            }
            $r=Invoke-OfficialDownloadAndInstall -Label $item.Name -Uri $item.Uri -Destination $dest -Arguments '' -Install
            if($script:DownloadAllContentMode){
                if($r.Downloaded){
                    Write-Log "[$($item.Name)] NVIDIA package is archived. Execution is deferred until the global download gate passes." 'OK'
                }else{
                    Write-Log "[$($item.Name)] NVIDIA package download did not complete; global reconciliation will keep installation blocked." 'WARN'
                }
                continue
            }
            if($r.Installed){
                Set-Content -LiteralPath $marker -Value ("Completed $(Get-Date -Format o)") -Encoding UTF8
                Write-Log "[$($item.Name)] Official NVIDIA executable installer completed and was recorded in the persistent utility checkpoint." 'OK'
            }else{
                Write-Log "[$($item.Name)] Official NVIDIA executable installer did not report successful completion. It remains the utility checkpoint for the next invocation." 'WARN'
            }
        }


    }

    if($script:OemBrand -eq 'ASUS'){
    # ASUS software is applicable only to ASUS systems; this is not a script-access restriction.
    # Full offline Armoury Crate package. ASUS currently publishes 1.5.0.7 / 4.99 GB from the
    # official support page. It is downloaded in full; the package is intentionally not treated as
    # a generic /S executable because ASUS documents device selection/installation behavior for it.
    $acRoot=Join-Path $utilRoot 'ASUS Armoury Crate';New-Item -ItemType Directory -Force -Path $acRoot|Out-Null
    try{
        $acHtml=(Invoke-WebRequest -Uri 'https://www.asus.com/au/supportonly/armoury%20crate/helpdesk_download/' -UseBasicParsing -TimeoutSec 60 -Headers @{'User-Agent'='Mozilla/5.0 (Windows NT 10.0; Win64; x64) ROG-G635LW-Installer-v64'}).Content
        $acLinks=[regex]::Matches([string]$acHtml,'https?://[^"''\s<>]+')|ForEach-Object{$_.Value}|Where-Object{$_ -match '(?i)dlcdnets\.asus\.com|dlcdnwebimgs\.asus\.com'}|Where-Object{$_ -match '(?i)Armoury|Armoury_Crate|ArmouryCrate|Full_Installation|Full.*Package'}|Select-Object -Unique
        $acFull=$acLinks|Where-Object{$_ -match '(?i)Full.*(Installation|Package)|Armoury_Crate_Full'}|Select-Object -First 1
        $acSmall=$acLinks|Where-Object{$_ -notmatch '(?i)Full.*(Installation|Package)' -and $_ -match '(?i)ArmouryCrateInstallTool|Armoury.*Installer'}|Select-Object -First 1
        if($acFull){$acDest=Join-Path $acRoot 'Armoury Crate Full Installation Package.zip';Invoke-FileDownloadWithProgress -Uri $acFull -Destination $acDest -Label 'ASUS Armoury Crate Full Installation Package' -ExpectedSHA256 'FCF9D0ECF3350837F68F1223F452CB0E1CD7B8F28753AC6ECC4376C792ACBD87'|Out-Null}else{Write-Log 'ASUS Armoury Crate full-package URL was not exposed in raw HTML; the ASUS catalog remains the fallback source and will independently include its package if available.' 'INFO'}
        if($acSmall){$acSmallDest=Join-Path $acRoot 'Armoury Crate & Aura Creator Installer.zip';Invoke-FileDownloadWithProgress -Uri $acSmall -Destination $acSmallDest -Label 'ASUS Armoury Crate & Aura Creator Installer' -ExpectedSHA256 'A0C3181B135C0439F12338D6D6B77181B54A62BC44C1FE95C57945F1735D54E1'|Out-Null}
    }catch{Write-Log "Armoury Crate full-package lookup failed: $($_.Exception.Message)" 'WARN'}
    }

    $unmapped=@()
    foreach($d in @($Devices)){
        $fam=Get-DeviceComponentFamily -Device $d
        if($fam -and -not @(Get-ManufacturerStoreProfiles -Device $d).Count){
            $unmapped += [pscustomobject]@{Device=$d.Name;PNP=$d.PNPDeviceID;Family=$fam;Vendor=Get-HardwareVendor -Device $d}
        }
    }
    if($unmapped.Count -gt 0){
        Write-Log "Manufacturer driver-store coverage report: $($unmapped.Count) detected device(s) have no safe manufacturer package profile. These remain in-box-driver candidates; no third-party driver is guessed." 'WARN'
        foreach($u in $unmapped){Write-Log "  UNMAPPED MANUFACTURER DEVICE: $($u.Vendor) | $($u.Family) | $($u.Device) | $($u.PNP)" 'WARN'}
    } else {
        Write-Log 'Manufacturer driver-store coverage report: every classified device has an official manufacturer profile or an explicit safe fallback.' 'OK'
    }

    Write-Log "Manufacturer/utility download archive is at $utilRoot" 'OK'
    Write-Log 'No automatic CPU/GPU overclock, undervolt, voltage, power-limit or fan-profile changes are applied.' 'OK'
}
function Save-State {
    param(
        [int]$RebootCount,
        [int]$UpdatePass,
        [bool]$PostDetectionComplete,
        [bool]$RebootPending,
        [bool]$AsusPackagePhaseComplete=$false
    )
    $script:CurrentRebootCount = $RebootCount
    $script:CurrentUpdatePass = $UpdatePass
    [pscustomobject]@{
        Version=$Version
        RebootCount=$RebootCount
        UpdatePass=$UpdatePass
        PostDetectionComplete=$PostDetectionComplete
        RebootPending=$RebootPending
        AsusPackagePhaseComplete=$AsusPackagePhaseComplete
        Updated=(Get-Date).ToString('o')
    } | ConvertTo-Json | Set-Content -LiteralPath $StateFile -Encoding UTF8
}

function Register-ResumeTask {
    # v91: use ONE interactive logon resume mechanism. The prior combination of a
    # SYSTEM/AtStartup scheduled task and a per-user Startup batch could launch two
    # copies at boot (one normal/SYSTEM invocation and one elevated -Resume invocation).
    # The one-shot scheduled task directly invokes the full workflow with -Resume -ApplyTweaks.
    try {
        try { Unregister-ScheduledTask -TaskName $TaskName -Confirm:$false -ErrorAction SilentlyContinue } catch {}
        $ok=Register-LogonResumeTask
        if(-not $ok){ throw 'The one-shot elevated interactive logon task could not be registered.' }
        Write-Log 'v94 SINGLE-INSTANCE RESUME: one elevated interactive logon task directly invokes PowerShell with -Resume -ApplyTweaks; legacy resume tasks and Startup batches are removed. A global mutex blocks any concurrent duplicate process.' 'OK'
        return $true
    } catch {
        Write-Log "Could not register the single elevated -Resume logon task: $($_.Exception.Message)" 'ERROR'
        return $false
    }
}
function Remove-ResumeTask {
    param([ValidateSet('ApplyTweaks','uPNPDevicesInstall')][string]$RunMode=$script:SelectedRunMode)
    try {
        if($RunMode -eq 'ApplyTweaks'){
            Get-ScheduledTask -ErrorAction SilentlyContinue |
                Where-Object { $_.TaskName -match '^ROG-G635LW-Installer-v\d+-Resume$' } |
                Unregister-ScheduledTask -Confirm:$false -ErrorAction SilentlyContinue
        }else{Unregister-ScheduledTask -TaskName $TaskName -Confirm:$false -ErrorAction SilentlyContinue}
    } catch {}
    if($RunMode -eq 'ApplyTweaks'){
        try {
            $startupDir=Join-Path $TargetUserRoot 'AppData\Roaming\Microsoft\Windows\Start Menu\Programs\Startup'
            if(Test-Path -LiteralPath $startupDir){
                Get-ChildItem -LiteralPath $startupDir -Filter 'ROG-G635LW-Installer-v*-Resume.bat' -File -ErrorAction SilentlyContinue |
                    Remove-Item -Force -ErrorAction SilentlyContinue
            }
        } catch {}
    }
}

function Install-FinalArmouryCrateAuraStage {
    param(
        [Parameter(Mandatory)]$Devices,
        [Parameter(Mandatory)]$AsusPackages,
        [Parameter(Mandatory)]$InstalledSoftware
    )
    Write-Log 'STAGE 07H - FINAL ASUS ARMOURY CRATE / AURA SOFTWARE FINALIZATION (after all NVIDIA/manufacturer packages)' 'STEP'
    Write-Log 'Armoury Crate/Aura is software, not a device driver. This final stage runs after NVIDIA and manufacturer utilities. Optional Store companions never block this stage or open their UI.' 'INFO'

    $root=Join-Path $DownloadRoot '04 Final ASUS Armoury Crate and Aura';New-Item -ItemType Directory -Force -Path $root|Out-Null

    # Required final ordering: MyASUS immediately before the Armoury Crate/Aura prerequisite and installer stage.
    if($script:DownloadAllContentMode){[void](Install-MyASUS)} elseif(-not (Install-MyASUS)){        Write-Log 'Optional MyASUS Store companion was unavailable; continuing with the official ASUS Armoury Crate/Aura executable stage.' 'ERROR'
        return $false
    }


    # Prerequisite packages from the G635LW catalog. If they are already present in the ASUS archive,
    # reuse them. Otherwise use the official catalog row when available.
    $control=@($AsusPackages | Where-Object { [string]$_.Title -match '(?i)Armoury Crate Control Interface' } | Sort-Object Version -Descending | Select-Object -First 1)
    $system=@($AsusPackages | Where-Object { [string]$_.Title -match '(?i)ASUS System Control Interface' } | Sort-Object Version -Descending | Select-Object -First 1)
    foreach($p in @($system+$control)){
        if(-not $p){continue}
        $safe=(([string]$p.Title)+' '+[string]$p.Version+' '+([IO.Path]::GetFileName(([uri]$p.DownloadUrl).AbsolutePath))) -replace '[\/:*?"<>|]','_'
        $dest=Join-Path $root $safe
        $ready=$false
        if(Test-Path $dest){try{$ready=((Get-Item $dest).Length -gt 0)}catch{}}
        if(-not $ready){if(Test-Path -LiteralPath (Join-Path $DownloadRoot 'ALL-CONTENT-DOWNLOAD-COMPLETE.json')){Write-Log "Final ASUS prerequisite '$($p.Title)' is missing after the global download phase; no network download is permitted." 'ERROR';continue}else{Invoke-FileDownloadWithProgress -Uri $p.DownloadUrl -Destination $dest -Label "Final ASUS prerequisite $($p.Title)" -ExpectedSHA256 ([string]$p.SHA256)|Out-Null}}
        if(Test-Path $dest){
            if($script:DownloadAllContentMode){Write-Log "Final ASUS prerequisite '$($p.Title)' downloaded; installation deferred until the global content-download phase is complete." 'OK';continue}
            try{
                $extract=Join-Path $root (([IO.Path]::GetFileNameWithoutExtension($dest))+'-Extracted')
                $inst=Get-InstallerFromPackage -PackagePath $dest -ExtractDirectory $extract
                if($inst){$pr=Invoke-UnattendedInstaller -Label "Final ASUS prerequisite $($p.Title)" -Path $inst.Path -Arguments $inst.Arguments -Mode $inst.Kind -WorkingDirectory $root;Write-Log "Final ASUS prerequisite '$($p.Title)' exit code $($pr.ExitCode)." $(if($pr.Installed){'OK'}else{'WARN'})}
            }catch{Write-Log "Final ASUS prerequisite '$($p.Title)' failed: $($_.Exception.Message)" 'WARN'}
        }
    }

    # Prefer the current ASUS catalog Armoury Crate & Aura Creator installer. The G635LW page
    # documents that this installer installs Armoury Crate, Aura Creator and prerequisite services.
    $ac=@($AsusPackages | Where-Object { [string]$_.Title -match '(?i)Armoury Crate.*Aura Creator Installer|Armoury Crate.*Installer' } | Sort-Object Version -Descending | Select-Object -First 1)
    if(-not $ac){
        Write-Log 'No Armoury Crate/Aura Creator installer row was exposed by the current G635LW catalog; Armoury Crate Store companion remains the fallback.' 'WARN'
    } else {
        $fileName='Armoury Crate & Aura Creator Installer.zip'
        $dest=Join-Path $root $fileName
        $ready=$false
        if(Test-Path $dest){
            try{if([string]$ac.SHA256 -match '^[A-Fa-f0-9]{64}$'){$ready=((Get-FileHash -LiteralPath $dest -Algorithm SHA256).Hash -ieq [string]$ac.SHA256)}else{$ready=((Get-Item $dest).Length -gt 0)}}catch{}
        }
        if(-not $ready){if(Test-Path -LiteralPath (Join-Path $DownloadRoot 'ALL-CONTENT-DOWNLOAD-COMPLETE.json')){Write-Log 'Final ASUS Armoury Crate/Aura Creator payload is missing after the global download phase; no network download is permitted.' 'ERROR';return $false}else{$ready=Invoke-FileDownloadWithProgress -Uri $ac.DownloadUrl -Destination $dest -Label 'FINAL ASUS Armoury Crate & Aura Creator Installer' -ExpectedSHA256 ([string]$ac.SHA256)}}
        if($ready){
            if($script:DownloadAllContentMode){Write-Log 'Final ASUS Armoury Crate/Aura Creator payload downloaded; installation deferred until all content sources are complete.' 'OK';return $true}
            try{
                $extract=Join-Path $root 'Armoury Crate & Aura Creator Extracted'
                $inst=Get-InstallerFromPackage -PackagePath $dest -ExtractDirectory $extract
                if($inst){
                    Write-Log 'Launching the official Armoury Crate/Aura Creator installer only if the archive exposes an approved unattended/no-restart entry point.' 'STEP'
                    $p=Invoke-UnattendedInstaller -Label 'Final Armoury Crate/Aura Creator' -Path $inst.Path -Arguments $inst.Arguments -Mode $inst.Kind -WorkingDirectory $extract
                    Write-Log "Final Armoury Crate/Aura installer exit code: $($p.ExitCode)." $(if($p.Installed){'OK'}else{'WARN'})
                    if(Test-Path $extract){[void](Invoke-PackageCompanionExecutables -ExtractDirectory $extract -PrimaryPath $inst.Path -PackageTitle 'Armoury Crate & Aura Creator final stage')}
                }
            }catch{Write-Log "Final Armoury Crate/Aura installation failed: $($_.Exception.Message)" 'WARN'}
        }
    }

    Write-Log 'Final Armoury/Aura Store handling: MyASUS was checked/attempted as a best-effort optional Store companion; no Store application was launched. Armoury Crate/Aura executable installation remains the final ASUS software stage.' 'INFO'
    Write-Log 'FINAL ASUS ARMOURY CRATE / AURA stage complete. No PnP or installed-state re-detection was performed.' 'OK'
    return $true
}

function Write-FinalReport {
    param($Model,$OS,$Bios,$Devices,$InstalledDrivers,$RebootCount,$UpdatePass)

    $bad=@($Devices | Where-Object {$_.ConfigManagerErrorCode -and $_.ConfigManagerErrorCode -ne 0})

    $driverInventory = Join-Path $Base 'Driver-Inventory.csv'
    try {
        # v33: export the exact STAGE 06 driver baseline captured once at the start.
        # Do not query Win32_PnPSignedDriver again here.
        @($InstalledDrivers) |
            Select-Object DeviceName,Manufacturer,DriverVersion,DriverDate,InfName,DeviceID,IsSigned |
            Export-Csv -NoTypeInformation -Encoding UTF8 -LiteralPath $driverInventory
    } catch {
        Write-Log "Could not write the STAGE 06 driver baseline inventory: $($_.Exception.Message)" 'WARN'
    }

    # PowerShell 5.1 does not accept a bare `if` statement as an expression
    # inside an array literal. Resolve this conditional string before building
    # the report array, then insert the resulting scalar value.
    if($script:HasG635LWCatalogMatch){
        $catalogMatchReportLine = 'This system also matches the ASUS G635LW catalog, which is an optional model-specific source and not an installer access requirement.'
    } else {
        $catalogMatchReportLine = 'The G635LW-specific ASUS catalog does not match this system; mapped OEM and component-vendor routes are attempted on a best-effort basis.'
    }

    @(
        'PHREAK-HELPER — UNIVERSAL WINDOWS 11 HARDWARE-MATCHED INSTALLER v94'
        "Completed: $(Get-Date)"
        "Model: $Model"
        "Windows: $($OS.DisplayVersion) build $($OS.Build).$($OS.UBR)"
        "BIOS: $($Bios.SMBIOSBIOSVersion)"
        "Restart/resume checkpoints recorded: $RebootCount"
        "PnP configuration errors in final inventory: $($bad.Count)"
        "Driver inventory: $driverInventory"
        "Logs: $LogDir"
        "Driver/software archive: $DownloadRoot"
        "No make/model allowlist is applied. OEM/component-vendor coverage is best-effort and depends on detected hardware, mapped manufacturer routes, regional catalog access, and packages that can be safely associated with the model or live hardware IDs. BIOS/firmware flashing and automatic overclock/undervolt/tuning remain excluded. Windows Update driver fallback is disabled by policy."
        $catalogMatchReportLine
    ) | Set-Content -LiteralPath $ReportFile -Encoding UTF8

    Write-Log "Final report: $ReportFile" 'OK'
    Write-Log "Driver inventory: $driverInventory" 'OK'
}

function Get-ActiveHdrDisplayStates {
    if(-not ('PhreakDisplayConfigV942' -as [type])){
        $source=@'
using System;
using System.Collections.Generic;
using System.ComponentModel;
using System.Runtime.InteropServices;

public static class PhreakDisplayConfigV942 {
    [StructLayout(LayoutKind.Sequential)] public struct LUID { public uint LowPart; public int HighPart; }
    [StructLayout(LayoutKind.Sequential)] public struct HEADER { public int type; public uint size; public LUID adapterId; public uint id; }
    [StructLayout(LayoutKind.Sequential)] public struct SOURCE_INFO { public LUID adapterId; public uint id; public uint modeInfoIdx; public uint statusFlags; }
    [StructLayout(LayoutKind.Sequential)] public struct RATIONAL { public uint Numerator; public uint Denominator; }
    [StructLayout(LayoutKind.Sequential)] public struct TARGET_INFO { public LUID adapterId; public uint id; public uint modeInfoIdx; public uint outputTechnology; public uint rotation; public uint scaling; public RATIONAL refreshRate; public uint scanLineOrdering; public int targetAvailable; public uint statusFlags; }
    [StructLayout(LayoutKind.Sequential)] public struct PATH_INFO { public SOURCE_INFO sourceInfo; public TARGET_INFO targetInfo; public uint flags; }
    [StructLayout(LayoutKind.Sequential)] public struct ADVANCED_COLOR_INFO { public HEADER header; public uint value; public uint colorEncoding; public uint bitsPerColorChannel; }
    [StructLayout(LayoutKind.Sequential)] public struct ADVANCED_COLOR_INFO_2 { public HEADER header; public uint value; public uint colorEncoding; public uint bitsPerColorChannel; public uint activeColorMode; }
    [StructLayout(LayoutKind.Sequential)] public struct SET_ADVANCED_COLOR_STATE { public HEADER header; public uint enableAdvancedColor; }
    [StructLayout(LayoutKind.Sequential)] public struct SET_HDR_STATE { public HEADER header; public uint enableHdr; }
    public sealed class DisplayState { public LUID AdapterId; public uint TargetId; public bool HdrSupported; public bool HdrEnabled; public bool ForceDisabled; public uint ColorEncoding; public uint BitsPerColorChannel; public int QueryStatus; public bool HdrSpecificApi; }

    [DllImport("user32.dll", EntryPoint="GetDisplayConfigBufferSizes")] private static extern int GetDisplayConfigBufferSizes(uint flags, out uint pathCount, out uint modeCount);
    [DllImport("user32.dll", EntryPoint="QueryDisplayConfig")] private static extern int QueryDisplayConfig(uint flags, ref uint pathCount, [Out] PATH_INFO[] paths, ref uint modeCount, IntPtr modes, IntPtr topologyId);
    [DllImport("user32.dll", EntryPoint="DisplayConfigGetDeviceInfo")] private static extern int DisplayConfigGetDeviceInfo(ref ADVANCED_COLOR_INFO request);
    [DllImport("user32.dll", EntryPoint="DisplayConfigGetDeviceInfo")] private static extern int DisplayConfigGetDeviceInfo2(ref ADVANCED_COLOR_INFO_2 request);
    [DllImport("user32.dll", EntryPoint="DisplayConfigSetDeviceInfo")] private static extern int DisplayConfigSetDeviceInfo(ref SET_ADVANCED_COLOR_STATE request);
    [DllImport("user32.dll", EntryPoint="DisplayConfigSetDeviceInfo")] private static extern int DisplayConfigSetDeviceInfo2(ref SET_HDR_STATE request);
    [DllImport("user32.dll", EntryPoint="SetDisplayConfig")] private static extern int SetDisplayConfig(uint pathCount, [In] PATH_INFO[] paths, uint modeCount, IntPtr modes, uint flags);

    public static DisplayState[] GetActive(uint windowsBuild) {
        const uint QDC_ONLY_ACTIVE_PATHS = 2;
        uint pathCount, modeCount;
        int rc = GetDisplayConfigBufferSizes(QDC_ONLY_ACTIVE_PATHS, out pathCount, out modeCount);
        if (rc != 0) throw new Win32Exception(rc);
        for (int attempt = 0; attempt < 3; attempt++) {
            PATH_INFO[] paths = new PATH_INFO[Math.Max(1, (int)pathCount)];
            int modeBytes = Math.Max(64, checked((int)Math.Max(1u, modeCount) * 64));
            IntPtr modes = Marshal.AllocHGlobal(modeBytes);
            try {
                uint p = pathCount, m = modeCount;
                rc = QueryDisplayConfig(QDC_ONLY_ACTIVE_PATHS, ref p, paths, ref m, modes, IntPtr.Zero);
                if (rc == 122) { rc = GetDisplayConfigBufferSizes(QDC_ONLY_ACTIVE_PATHS, out pathCount, out modeCount); if (rc != 0) throw new Win32Exception(rc); continue; }
                if (rc != 0) throw new Win32Exception(rc);
                List<DisplayState> result = new List<DisplayState>();
                for (int i = 0; i < p; i++) {
                    if (windowsBuild >= 26100u) {
                        ADVANCED_COLOR_INFO_2 hdrInfo = new ADVANCED_COLOR_INFO_2();
                        hdrInfo.header.type = 15; // GET_ADVANCED_COLOR_INFO_2 (Windows 11 24H2+)
                        hdrInfo.header.size = (uint)Marshal.SizeOf(typeof(ADVANCED_COLOR_INFO_2));
                        hdrInfo.header.adapterId = paths[i].targetInfo.adapterId; hdrInfo.header.id = paths[i].targetInfo.id;
                        int hdrRc = DisplayConfigGetDeviceInfo2(ref hdrInfo);
                        if (hdrRc == 0) {
                            result.Add(new DisplayState {
                                AdapterId = paths[i].targetInfo.adapterId,
                                TargetId = paths[i].targetInfo.id,
                                HdrSupported = (hdrInfo.value & 16u) != 0,
                                HdrEnabled = hdrInfo.activeColorMode == 2u,
                                ForceDisabled = (hdrInfo.value & 8u) != 0,
                                ColorEncoding = hdrInfo.colorEncoding,
                                BitsPerColorChannel = hdrInfo.bitsPerColorChannel,
                                QueryStatus = 0,
                                HdrSpecificApi = true
                            });
                        } else {
                            result.Add(new DisplayState { AdapterId = paths[i].targetInfo.adapterId, TargetId = paths[i].targetInfo.id, QueryStatus = hdrRc, HdrSpecificApi = true });
                        }
                        continue;
                    }
                    ADVANCED_COLOR_INFO info = new ADVANCED_COLOR_INFO();
                    info.header.type = 9; info.header.size = (uint)Marshal.SizeOf(typeof(ADVANCED_COLOR_INFO));
                    info.header.adapterId = paths[i].targetInfo.adapterId; info.header.id = paths[i].targetInfo.id;
                    int colorRc = DisplayConfigGetDeviceInfo(ref info);
                    if (colorRc != 0) {
                        result.Add(new DisplayState { AdapterId = paths[i].targetInfo.adapterId, TargetId = paths[i].targetInfo.id, QueryStatus = colorRc, HdrSpecificApi = false });
                        continue;
                    }
                    result.Add(new DisplayState {
                        AdapterId = paths[i].targetInfo.adapterId,
                        TargetId = paths[i].targetInfo.id,
                        HdrSupported = (info.value & 1u) != 0,
                        HdrEnabled = (info.value & 2u) != 0,
                        ForceDisabled = (info.value & 8u) != 0,
                        ColorEncoding = info.colorEncoding,
                        BitsPerColorChannel = info.bitsPerColorChannel,
                        QueryStatus = 0,
                        HdrSpecificApi = false
                    });
                }
                return result.ToArray();
            } finally { Marshal.FreeHGlobal(modes); }
        }
        throw new Win32Exception(122);
    }

    public static int SetHdr(LUID adapterId, uint targetId, bool enabled, uint windowsBuild) {
        if (windowsBuild >= 26100u) {
            SET_HDR_STATE hdrRequest = new SET_HDR_STATE();
            hdrRequest.header.type = 16; // SET_HDR_STATE (Windows 11 24H2+)
            hdrRequest.header.size = (uint)Marshal.SizeOf(typeof(SET_HDR_STATE));
            hdrRequest.header.adapterId = adapterId; hdrRequest.header.id = targetId; hdrRequest.enableHdr = enabled ? 1u : 0u;
            return DisplayConfigSetDeviceInfo2(ref hdrRequest);
        }
        SET_ADVANCED_COLOR_STATE request = new SET_ADVANCED_COLOR_STATE();
        request.header.type = 10; request.header.size = (uint)Marshal.SizeOf(typeof(SET_ADVANCED_COLOR_STATE));
        request.header.adapterId = adapterId; request.header.id = targetId; request.enableAdvancedColor = enabled ? 1u : 0u;
        return DisplayConfigSetDeviceInfo(ref request);
    }

    public static int DisableDynamicRefreshRate(uint windowsBuild) {
        if (windowsBuild < 22000u) return 50; // Windows 10 has no Windows 11 DRR path flag.
        const uint QDC_ONLY_ACTIVE_PATHS = 0x00000002;
        const uint QDC_VIRTUAL_MODE_AWARE = 0x00000010;
        const uint QDC_VIRTUAL_REFRESH_RATE_AWARE = 0x00000040;
        const uint SDC_USE_SUPPLIED_DISPLAY_CONFIG = 0x00000020;
        const uint SDC_APPLY = 0x00000080;
        const uint SDC_SAVE_TO_DATABASE = 0x00000200;
        const uint SDC_VIRTUAL_MODE_AWARE = 0x00008000;
        const uint SDC_VIRTUAL_REFRESH_RATE_AWARE = 0x00020000;
        const uint DISPLAYCONFIG_PATH_BOOST_REFRESH_RATE = 0x00000010;
        uint queryFlags = QDC_ONLY_ACTIVE_PATHS | QDC_VIRTUAL_MODE_AWARE | QDC_VIRTUAL_REFRESH_RATE_AWARE;
        for (int attempt = 0; attempt < 3; attempt++) {
            uint pathCount, modeCount;
            int rc = GetDisplayConfigBufferSizes(queryFlags, out pathCount, out modeCount);
            if (rc != 0) return rc;
            PATH_INFO[] paths = new PATH_INFO[Math.Max(1, (int)pathCount)];
            int modeBytes = Math.Max(64, checked((int)Math.Max(1u, modeCount) * 64));
            IntPtr modes = Marshal.AllocHGlobal(modeBytes);
            try {
                uint p = pathCount, m = modeCount;
                rc = QueryDisplayConfig(queryFlags, ref p, paths, ref m, modes, IntPtr.Zero);
                if (rc == 122) continue;
                if (rc != 0) return rc;
                bool changed = false;
                for (int i = 0; i < p; i++) {
                    if ((paths[i].flags & DISPLAYCONFIG_PATH_BOOST_REFRESH_RATE) != 0) {
                        paths[i].flags &= ~DISPLAYCONFIG_PATH_BOOST_REFRESH_RATE;
                        changed = true;
                    }
                }
                if (!changed) return 0;
                uint setFlags = SDC_USE_SUPPLIED_DISPLAY_CONFIG | SDC_APPLY | SDC_SAVE_TO_DATABASE | SDC_VIRTUAL_MODE_AWARE | SDC_VIRTUAL_REFRESH_RATE_AWARE;
                return SetDisplayConfig(p, paths, m, m > 0 ? modes : IntPtr.Zero, setFlags);
            } finally { Marshal.FreeHGlobal(modes); }
        }
        return 122;
    }
}
'@
        Add-Type -TypeDefinition $source -Language CSharp -ErrorAction Stop|Out-Null
    }
    $windowsBuild=0
    try{$windowsBuild=[int](Get-ItemProperty -LiteralPath 'HKLM:\SOFTWARE\Microsoft\Windows NT\CurrentVersion' -Name CurrentBuildNumber -ErrorAction Stop).CurrentBuildNumber}catch{}
    if($windowsBuild -lt 1){$windowsBuild=[Environment]::OSVersion.Version.Build}
    return @([PhreakDisplayConfigV942]::GetActive([uint32]$windowsBuild))
}

function Test-InstalledStorePackageByName {
    param([Parameter(Mandatory)][string]$NamePattern)
    try{return (@(Get-AppxPackage -AllUsers -ErrorAction SilentlyContinue | Where-Object {[string]$_.Name -match $NamePattern}).Count -gt 0)}catch{return $false}
}

function Install-DisplayStoreComponent {
    param([Parameter(Mandatory)][string]$PackageId,[Parameter(Mandatory)][string]$Name,[Parameter(Mandatory)][string]$CacheDirectory,[Parameter(Mandatory)][string]$NamePattern,[string]$WingetPath='')
    New-Item -ItemType Directory -Force -Path $CacheDirectory|Out-Null
    $cacheResult=$null
    if(-not [string]::IsNullOrWhiteSpace($WingetPath)){
        try{$cacheResult=Save-StorePackageToOfflineCache -WingetPath $WingetPath -PackageId $PackageId -CacheDirectory $CacheDirectory -Label $Name -NamePattern $NamePattern}catch{Write-Log "[$Name] Store package caching raised an exception; continuing with local payload and Store installation options: $($_.Exception.Message)" 'INFO'}
    }
    $payloadDirectory=$CacheDirectory
    if($cacheResult -and $cacheResult.Succeeded -and $cacheResult.Directory){$payloadDirectory=[string]$cacheResult.Directory}
    $expectedPayloadVersion=if($cacheResult -and $cacheResult.Succeeded){[string]$cacheResult.Version}else{''}

    if(Test-InstalledStorePackageByName -NamePattern $NamePattern){Write-Log "$Name is already registered in the AppX package inventory." 'OK';return $true}
    if(((-not $cacheResult) -or $cacheResult.Succeeded) -and (Install-DownloadedStorePayload -Directory $payloadDirectory -NamePattern $NamePattern -ExpectedVersion $expectedPayloadVersion)){Write-Log "$Name was installed from the portable offline archive." 'OK';return $true}
    if([string]::IsNullOrWhiteSpace($WingetPath)){Write-Log "$Name was not available in the offline archive and WinGet is unavailable; no Store transaction was started." 'INFO';return $false}
    if(-not (Initialize-MicrosoftStoreForCurrentUser)){Write-Log "$Name could not be installed because Microsoft Store is not ready for the current user. Any cached package files remain in the portable archive." 'INFO';return $false}

    try{$result=Invoke-WingetMsStoreInstall -WingetPath $WingetPath -PackageId $PackageId -Exact -Silent -TimeoutSeconds 240}
    catch{$result=[pscustomobject]@{ExitCode=-1};Write-Log "$Name Store transaction raised an exception: $($_.Exception.Message)" 'INFO'}
    if([int]$result.ExitCode -in @(0,3010)){
        if(Test-InstalledStorePackageByName -NamePattern $NamePattern){Write-Log "$Name Store installation completed and was found in the AppX package inventory." 'OK';return $true}
        Write-Log "$Name Store transaction returned $($result.ExitCode), but the package was not confirmed in the AppX inventory." 'WARN'
        return $false
    }
    Write-Log "$Name was unavailable or could not be installed in this Store session (WinGet exit code $($result.ExitCode))." 'INFO'
    return $false
}

function Set-PotPlayerDesktopShortcut {
    $appId=''
    try{
        $startApp=@(Get-StartApps -ErrorAction SilentlyContinue | Where-Object {[string]$_.Name -match '(?i)PotPlayer'} | Select-Object -First 1)
        if($startApp.Count -gt 0){$appId=[string]$startApp[0].AppID}
    }catch{}
    if(-not $appId){
        try{
            $package=@(Get-AppxPackage -AllUsers -ErrorAction SilentlyContinue | Where-Object {"$($_.Name) $($_.PackageFamilyName)" -match '(?i)PotPlayer'} | Select-Object -First 1)
            if($package.Count -gt 0 -and [string]$package[0].PackageFamilyName){$appId=([string]$package[0].PackageFamilyName)+'!App'}
        }catch{}
    }
    if(-not $appId){Write-Log '[PotPlayer] The Store app was installed or detected, but Windows did not expose its AppsFolder ID. The Desktop shortcut could not be created.' 'WARN';return $false}
    $desktop=[Environment]::GetFolderPath('DesktopDirectory')
    if(-not $desktop){Write-Log '[PotPlayer] Windows did not expose the current user Desktop folder; the Desktop shortcut could not be created.' 'WARN';return $false}
    $linkPath=Join-Path $desktop 'PotPlayer.lnk'
    try{
        New-Item -ItemType Directory -Force -Path $desktop -ErrorAction Stop|Out-Null
        $shell=New-Object -ComObject WScript.Shell
        try{
            $shortcut=$shell.CreateShortcut($linkPath)
            $shortcut.TargetPath=Join-Path $env:SystemRoot 'explorer.exe'
            $shortcut.Arguments='shell:AppsFolder\'+$appId
            $shortcut.WorkingDirectory=$desktop
            $shortcut.Description='Open PotPlayer'
            $shortcut.IconLocation=(Join-Path $env:SystemRoot 'explorer.exe')+',0'
            $shortcut.Save()
        }finally{if($shell){[void][Runtime.InteropServices.Marshal]::ReleaseComObject($shell)}}
        Write-Log "[PotPlayer] Created the current user's Desktop shortcut: $linkPath" 'OK'
        return $true
    }catch{Write-Log "[PotPlayer] Desktop shortcut creation failed: $($_.Exception.Message)" 'WARN';return $false}
}

function Install-UniversalMediaStoreApp {
    param([Parameter(Mandatory)]$App,[Parameter(Mandatory)][string]$CacheDirectory,[string]$WingetPath='')
    if(Test-InstalledStorePackageByName -NamePattern ([string]$App.Pattern)){
        Write-Log "[$($App.Name)] Already registered in AppX; no Store payload download or deployment is needed." 'OK'
        return $true
    }
    if(Install-DownloadedStorePayload -Directory $CacheDirectory -NamePattern ([string]$App.Pattern)){
        Write-Log "[$($App.Name)] Installed from the Desktop offline cache." 'OK'
        return $true
    }
    if(-not $WingetPath){Write-Log "[$($App.Name)] No local Store payload was available and WinGet is unavailable; this Store app remains optional/deferred." 'WARN';return $false}
    if(-not (Initialize-MicrosoftStoreForCurrentUser)){Write-Log "[$($App.Name)] Microsoft Store is not ready for this user; this Store app remains optional/deferred." 'WARN';return $false}
    try{$result=Invoke-WingetMsStoreInstall -WingetPath $WingetPath -PackageId ([string]$App.Id) -Exact -Silent -TimeoutSeconds 240}
    catch{$result=[pscustomobject]@{ExitCode=-1};Write-Log "[$($App.Name)] Store transaction failed: $($_.Exception.Message)" 'WARN'}
    if([int]$result.ExitCode -in @(0,3010) -and (Test-InstalledStorePackageByName -NamePattern ([string]$App.Pattern))){Write-Log "[$($App.Name)] Installed through the signed-in Microsoft Store transaction." 'OK';return $true}
    Write-Log "[$($App.Name)] Microsoft Store did not confirm the installation (WinGet exit code $($result.ExitCode)); it remains optional/deferred." 'WARN'
    return $false
}

function Test-OpenCodecComponentsInstalled {
    $playerRoots=@()
    if($env:ProgramFiles){$playerRoots+=,(Join-Path $env:ProgramFiles 'DAUM\PotPlayer')}
    $programFilesX86=[string]${env:ProgramFiles(x86)}
    if($programFilesX86){$playerRoots+=,(Join-Path $programFilesX86 'DAUM\PotPlayer')}
    try{
        foreach($package in @(Get-AppxPackage -AllUsers -ErrorAction SilentlyContinue | Where-Object {"$($_.Name) $($_.PackageFamilyName)" -match '(?i)PotPlayer'})){
            if([string]$package.InstallLocation){$playerRoots+=,[string]$package.InstallLocation}
        }
    }catch{}
    foreach($root in @($playerRoots|Where-Object{$_ -and (Test-Path -LiteralPath $_ -PathType Container)}|Select-Object -Unique)){
        $module=Join-Path $root 'Module'
        if(-not (Test-Path -LiteralPath $module -PathType Container)){continue}
        $ffmpeg=@(Get-ChildItem -LiteralPath $module -Recurse -File -ErrorAction SilentlyContinue | Where-Object {$_.Name -match '(?i)^FFmpeg.*64\.dll$'})
        $mvc=@(Get-ChildItem -LiteralPath $module -Recurse -File -ErrorAction SilentlyContinue | Where-Object {$_.Name -match '(?i)^libmfxsw64\.dll$'})
        if($ffmpeg.Count -gt 0 -and $mvc.Count -gt 0){return $true}
    }
    return $false
}

function Install-OpenCodecWithRequestedComponents {
    param([Parameter(Mandatory)][string]$InstallerPath)
    if($script:UnattendedRestartViolation){Write-Log '[OpenCodec] Launch blocked because an earlier installer reported a restart-suppression violation.' 'ERROR';return $false}
    if((Test-OpenCodecComponentsInstalled) -and -not $script:OverwriteExisting){Write-Log '[OpenCodec] FFmpeg 64-bit and Intel H.264 MVC component files are already present; installer replay is skipped.' 'OK';return $true}
    if((Test-OpenCodecComponentsInstalled) -and $script:OverwriteExisting){Write-Log '[OpenCodec] -Overwrite is enabled; replaying the selected component setup over the existing installation without calling an uninstaller.' 'WARN'}
    if(-not (Test-Path -LiteralPath $InstallerPath -PathType Leaf)){Write-Log "[OpenCodec] The archived installer is missing: $InstallerPath" 'ERROR';return $false}
    try{Add-Type -AssemblyName UIAutomationClient -ErrorAction Stop;Add-Type -AssemblyName UIAutomationTypes -ErrorAction Stop}catch{Write-Log "[OpenCodec] Windows UI Automation is unavailable ($($_.Exception.Message)); the installer remains archived and will not open a manual wizard." 'WARN';return $false}
    Write-Log '[OpenCodec] Starting the installer under UI Automation. Core Files, OpenCodec Files, FFmpeg Files, and Intel H.264 MVC Decoder are selected; restart controls are cleared.' 'STEP'
    $process=$null;$selectionConfirmed=$false;$deadline=(Get-Date).AddMinutes(15)
    try{
        $process=Start-Process -FilePath $InstallerPath -WorkingDirectory (Split-Path $InstallerPath -Parent) -PassThru -WindowStyle Normal -ErrorAction Stop
        while(-not $process.HasExited){
            $process.Refresh()
            if((Get-Date) -ge $deadline){
                Write-Log '[OpenCodec] UI Automation timed out after 15 minutes. The installer was closed without selecting a restart option.' 'ERROR'
                try{$process.CloseMainWindow()|Out-Null;if(-not $process.WaitForExit(5000)){$process.Kill()}}catch{}
                return $false
            }
            if($process.MainWindowHandle -ne [IntPtr]::Zero){
                try{
                    $root=[System.Windows.Automation.AutomationElement]::FromHandle([IntPtr]$process.MainWindowHandle)
                    $required=@('Core Files','OpenCodec Files','FFmpeg Files','Intel H.264 MVC Decoder')
                    $found=@{};$componentLabelVisible=$false
                    foreach($label in $required){
                        $condition=New-Object System.Windows.Automation.PropertyCondition([System.Windows.Automation.AutomationElement]::NameProperty,$label)
                        $elements=$root.FindAll([System.Windows.Automation.TreeScope]::Descendants,$condition)
                        if($elements.Count -gt 0){$componentLabelVisible=$true}
                        foreach($element in $elements){
                            try{
                                $toggle=$element.GetCurrentPattern([System.Windows.Automation.TogglePattern]::Pattern)
                                if($toggle.Current.ToggleState -ne [System.Windows.Automation.ToggleState]::On){$toggle.Toggle()}
                                if($toggle.Current.ToggleState -eq [System.Windows.Automation.ToggleState]::On){$found[$label]=$true;break}
                            }catch{}
                        }
                    }
                    if($found.Count -eq $required.Count){$selectionConfirmed=$true}
                    $restartOptionUnsafe=$false;$restartChoiceSeen=$false
                    $checkCondition=New-Object System.Windows.Automation.PropertyCondition([System.Windows.Automation.AutomationElement]::ControlTypeProperty,[System.Windows.Automation.ControlType]::CheckBox)
                    $checks=$root.FindAll([System.Windows.Automation.TreeScope]::Descendants,$checkCondition)
                    foreach($check in $checks){
                        if([string]$check.Current.Name -match '(?i)(restart|reboot|shut down|shutdown)'){
                            $restartChoiceSeen=$true
                            try{
                                $toggle=$check.GetCurrentPattern([System.Windows.Automation.TogglePattern]::Pattern)
                                if($toggle.Current.ToggleState -ne [System.Windows.Automation.ToggleState]::Off){$toggle.Toggle()}
                                if($toggle.Current.ToggleState -ne [System.Windows.Automation.ToggleState]::Off){$restartOptionUnsafe=$true}
                            }catch{$restartOptionUnsafe=$true}
                        }
                    }
                    $radioCondition=New-Object System.Windows.Automation.PropertyCondition([System.Windows.Automation.AutomationElement]::ControlTypeProperty,[System.Windows.Automation.ControlType]::RadioButton)
                    $radios=@($root.FindAll([System.Windows.Automation.TreeScope]::Descendants,$radioCondition))
                    $restartRadios=@($radios|Where-Object{[string]$_.Current.Name -match '(?i)(restart|reboot|shut.?down)'})
                    if($restartRadios.Count -gt 0){
                        $restartChoiceSeen=$true
                        $deferRadio=$restartRadios|Where-Object{[string]$_.Current.Name -match '(?i)(later|not now|no restart|defer|do not restart)'}|Select-Object -First 1
                        $deferSelected=$false
                        if($deferRadio){try{$deferRadio.GetCurrentPattern([System.Windows.Automation.SelectionItemPattern]::Pattern).Select();$deferSelected=[bool]$deferRadio.GetCurrentPattern([System.Windows.Automation.SelectionItemPattern]::Pattern).Current.IsSelected}catch{}}
                        $selectedUnsafe=$false
                        foreach($radio in $restartRadios){
                            $radioName=[string]$radio.Current.Name
                            if($radioName -match '(?i)(later|not now|no restart|defer|do not restart)'){continue}
                            try{if([bool]$radio.GetCurrentPattern([System.Windows.Automation.SelectionItemPattern]::Pattern).Current.IsSelected){$selectedUnsafe=$true}}catch{$restartOptionUnsafe=$true}
                        }
                        if($selectedUnsafe -or -not $deferSelected){$restartOptionUnsafe=$true}
                    }
                    $textCondition=New-Object System.Windows.Automation.PropertyCondition([System.Windows.Automation.AutomationElement]::ControlTypeProperty,[System.Windows.Automation.ControlType]::Text)
                    $texts=$root.FindAll([System.Windows.Automation.TreeScope]::Descendants,$textCondition)
                    $restartMentioned=$false
                    foreach($text in $texts){if([string]$text.Current.Name -match '(?i)(restart|reboot|shut down|shutdown)'){$restartMentioned=$true;break}}
                    $deferredActionTaken=$false
                    if($restartMentioned -and -not $restartChoiceSeen){
                        $buttonCondition=New-Object System.Windows.Automation.PropertyCondition([System.Windows.Automation.AutomationElement]::ControlTypeProperty,[System.Windows.Automation.ControlType]::Button)
                        $safeButtons=@($root.FindAll([System.Windows.Automation.TreeScope]::Descendants,$buttonCondition)|Where-Object{[string]$_.Current.Name -match '(?i)^No$|later|not now|no restart|defer|do not restart'})
                        if($safeButtons.Count -gt 0){
                            try{$safeButtons[0].GetCurrentPattern([System.Windows.Automation.InvokePattern]::Pattern).Invoke();$deferredActionTaken=$true}
                            catch{$restartOptionUnsafe=$true}
                        }else{$restartOptionUnsafe=$true}
                    }elseif($restartMentioned){
                        $buttonCondition=New-Object System.Windows.Automation.PropertyCondition([System.Windows.Automation.AutomationElement]::ControlTypeProperty,[System.Windows.Automation.ControlType]::Button)
                        $safeButtons=@($root.FindAll([System.Windows.Automation.TreeScope]::Descendants,$buttonCondition)|Where-Object{[string]$_.Current.Name -match '(?i)^No$|later|not now|no restart|defer|do not restart'})
                        if($safeButtons.Count -gt 0){try{$safeButtons[0].GetCurrentPattern([System.Windows.Automation.InvokePattern]::Pattern).Invoke();$deferredActionTaken=$true}catch{}}
                    }
                    $componentPage=$componentLabelVisible
                    if($restartOptionUnsafe){
                        Write-Log '[OpenCodec] The wizard exposed a restart choice that could not be positively set to a non-restart option. Cancelling this installer instead of advancing an ambiguous choice.' 'ERROR'
                        try{$process.CloseMainWindow()|Out-Null;if(-not $process.WaitForExit(5000)){$process.Kill()}}catch{}
                        return $false
                    }
                    if($componentPage -and -not $selectionConfirmed){
                        Write-Log '[OpenCodec] The component page is visible, but both requested codec selections could not be positively confirmed. Cancelling rather than installing with uncertain choices.' 'ERROR'
                        try{$process.CloseMainWindow()|Out-Null;if(-not $process.WaitForExit(5000)){$process.Kill()}}catch{}
                        return $false
                    }
                    if((-not $componentPage -or $selectionConfirmed) -and -not $restartOptionUnsafe -and -not $deferredActionTaken){
                        $buttonCondition=New-Object System.Windows.Automation.PropertyCondition([System.Windows.Automation.AutomationElement]::ControlTypeProperty,[System.Windows.Automation.ControlType]::Button)
                        $buttons=$root.FindAll([System.Windows.Automation.TreeScope]::Descendants,$buttonCondition)
                        foreach($button in $buttons){
                            $buttonName=[string]$button.Current.Name
                            if($buttonName -match '(?i)restart|reboot|shut.?down'){
                                if($buttonName -match '(?i)(later|not now|no|close|defer)'){
                                    try{$button.GetCurrentPattern([System.Windows.Automation.InvokePattern]::Pattern).Invoke();break}catch{}
                                }
                                continue
                            }
                            if($buttonName -match '(?i)^(I Agree|Agree|Accept|Yes|Next\s*>?|Install|Finish|Close|OK|Done)$'){
                                if($restartMentioned -and $buttonName -match '(?i)^(Yes|OK)$'){continue}
                                try{$button.GetCurrentPattern([System.Windows.Automation.InvokePattern]::Pattern).Invoke();break}catch{}
                            }
                        }
                    }
                }catch{}
            }
            Start-Sleep -Milliseconds 450
        }
        $exitCode=[int]$process.ExitCode
        if($exitCode -eq 1641){$script:UnattendedRestartViolation=$true;Write-Log '[OpenCodec] CRITICAL: the installer reported that it initiated a restart despite restart-option suppression. No later installer will be launched.' 'ERROR';return $false}
        if($exitCode -notin @(0,3010)){Write-Log "[OpenCodec] Installer exited with code $exitCode." 'WARN';return $false}
        if($exitCode -eq 3010){$script:UnattendedRebootPending=$true;Write-Log '[OpenCodec] A restart is required to finish setup; it was deferred and will not be initiated by the script.' 'WARN'}
        if((Test-OpenCodecComponentsInstalled) -and $selectionConfirmed){
            Write-Log '[OpenCodec] Installed after UI Automation confirmed all four selected x64 components: Core Files, OpenCodec Files, FFmpeg Files, and Intel H.264 MVC Decoder.' 'OK'
            return $true
        }
        Write-Log "[OpenCodec] Installer returned success ($exitCode), but the four requested setup selections and required FFmpeg 64-bit/Intel H.264 MVC files were not all confirmed. Check the PotPlayer installation path and component selections." 'ERROR'
        return $false
    }catch{Write-Log "[OpenCodec] Installation did not complete: $($_.Exception.Message)" 'WARN';return $false}
}

function Get-LavInstallationRoots {
    param([object[]]$InstalledSoftware=@())
    $roots=New-Object System.Collections.Generic.List[string]
    foreach($item in @($InstalledSoftware|Where-Object{[string]$_.DisplayName -match '(?i)^LAV Filters'})){
        $candidate=[string]$item.InstallLocation
        if($candidate){try{$candidate=[IO.Path]::GetFullPath($candidate.Trim())}catch{}}
        if($candidate -and @($roots|Where-Object{[string]::Equals($_,$candidate,[StringComparison]::OrdinalIgnoreCase)}).Count -eq 0){[void]$roots.Add($candidate)}
    }
    foreach($uninstallPath in @('HKLM:\SOFTWARE\Microsoft\Windows\CurrentVersion\Uninstall\*','HKLM:\SOFTWARE\WOW6432Node\Microsoft\Windows\CurrentVersion\Uninstall\*','HKCU:\SOFTWARE\Microsoft\Windows\CurrentVersion\Uninstall\*')){
        try{
            foreach($entry in @(Get-ItemProperty -Path $uninstallPath -ErrorAction SilentlyContinue|Where-Object{[string]$_.DisplayName -match '(?i)^LAV Filters' -and [string]$_.InstallLocation})){
                $candidate=[string]$entry.InstallLocation
                try{$candidate=[IO.Path]::GetFullPath($candidate.Trim())}catch{}
                if($candidate -and @($roots|Where-Object{[string]::Equals($_,$candidate,[StringComparison]::OrdinalIgnoreCase)}).Count -eq 0){[void]$roots.Add($candidate)}
            }
        }catch{}
    }
    foreach($programFiles in @([Environment]::GetFolderPath([Environment+SpecialFolder]::ProgramFiles),[Environment]::GetFolderPath([Environment+SpecialFolder]::ProgramFilesX86))){
        if($programFiles){$candidate=Join-Path $programFiles 'LAV Filters';if(@($roots|Where-Object{[string]::Equals($_,$candidate,[StringComparison]::OrdinalIgnoreCase)}).Count -eq 0){[void]$roots.Add($candidate)}}
    }
    return $roots.ToArray()
}

function ConvertTo-LavInstalledVersion {
    param([string]$VersionText)
    if([string]::IsNullOrWhiteSpace($VersionText)){return $null}
    $match=[regex]::Match($VersionText,'(?i)(?<major>\d+)\.(?<minor>\d+)(?:\.(?<patch>\d+))?(?:[-.](?<build>\d+))?')
    if(-not $match.Success){return $null}
    $major=[int]$match.Groups['major'].Value
    $minor=[int]$match.Groups['minor'].Value
    $patch=if($match.Groups['patch'].Success){[int]$match.Groups['patch'].Value}else{0}
    $build=if($match.Groups['build'].Success){[int]$match.Groups['build'].Value}else{0}
    try{return [version]::Parse(('{0}.{1}.{2}.{3}' -f $major,$minor,$patch,$build))}catch{return $null}
}

function Test-LavCoreComponentSet {
    param([string[]]$Roots=@(),[version]$TargetVersion=[version]'0.83.0.0')
    $required=@('x86\LAVSplitter.ax','x86\LAVAudio.ax','x86\LAVVideo.ax')
    if([Environment]::Is64BitOperatingSystem){$required+=@('x64\LAVSplitter.ax','x64\LAVAudio.ax','x64\LAVVideo.ax')}
    $bestRoot=''
    $bestMissing=@($required)
    $bestOutdated=@()
    $bestScore=-1
    foreach($root in @($Roots)){
        $missing=@($required|Where-Object{-not (Test-Path -LiteralPath (Join-Path $root $_) -PathType Leaf)})
        $outdated=New-Object System.Collections.Generic.List[string]
        foreach($relativePath in @($required|Where-Object{$_ -notin $missing})){
            $componentPath=Join-Path $root $relativePath
            $fileVersion=''
            try{$fileVersion=[string]([Diagnostics.FileVersionInfo]::GetVersionInfo($componentPath).FileVersion)}catch{}
            $parsedVersion=ConvertTo-LavInstalledVersion -VersionText $fileVersion
            if($null -eq $parsedVersion -or $parsedVersion -lt $TargetVersion){[void]$outdated.Add("$relativePath ($fileVersion)")}
        }
        if($missing.Count -eq 0 -and $outdated.Count -eq 0){return [pscustomobject]@{Complete=$true;Current=$true;Root=$root;Missing=@();Outdated=@();Version=$TargetVersion.ToString()}}
        $score=$required.Count-$missing.Count-$outdated.Count
        if($score -gt $bestScore){$bestScore=$score;$bestRoot=$root;$bestMissing=@($missing);$bestOutdated=@($outdated.ToArray())}
    }
    $bestComplete=($bestMissing.Count -eq 0)
    return [pscustomobject]@{Complete=$bestComplete;Current=$false;Root=$bestRoot;Missing=@($bestMissing);Outdated=@($bestOutdated);Version=$TargetVersion.ToString()}
}

function Test-LavFullComponentSet {
    param([string[]]$Roots=@())
    $required=@('x86\LAVSplitter.ax','x86\LAVAudio.ax','x86\LAVVideo.ax','x86\libmfxsw32.dll')
    if([Environment]::Is64BitOperatingSystem){$required+=@('x64\LAVSplitter.ax','x64\LAVAudio.ax','x64\LAVVideo.ax','x64\libmfxsw64.dll')}
    foreach($root in @($Roots)){
        $missing=@($required|Where-Object{-not (Test-Path -LiteralPath (Join-Path $root $_) -PathType Leaf)})
        if($missing.Count -eq 0){return [pscustomobject]@{Complete=$true;Root=$root;Missing=@()}}
    }
    $missing=$required
    if(@($Roots).Count -gt 0){
        foreach($root in @($Roots)){$candidateMissing=@($required|Where-Object{-not (Test-Path -LiteralPath (Join-Path $root $_) -PathType Leaf)});if($candidateMissing.Count -lt $missing.Count){$missing=$candidateMissing}}
    }
    return [pscustomobject]@{Complete=$false;Root='';Missing=@($missing)}
}

function Install-LavMvcPluginFromOfflineArchive {
    param([Parameter(Mandatory)][string]$InstallRoot,[Parameter(Mandatory)][string]$PluginDirectory,[Parameter(Mandatory)][string]$SevenZipPath)
    $targets=@([pscustomobject]@{Folder='x86';Archive='libmfxsw32-v3.7z';Plugin='libmfxsw32.dll'})
    if([Environment]::Is64BitOperatingSystem){$targets+=,[pscustomobject]@{Folder='x64';Archive='libmfxsw64-v3.7z';Plugin='libmfxsw64.dll'}}
    if(-not (Test-Path -LiteralPath $SevenZipPath -PathType Leaf)){Write-Log "[LAV MVC] Portable 7-Zip extractor is missing from the offline archive: $SevenZipPath" 'ERROR';return $false}
    foreach($target in $targets){
        $archivePath=Join-Path $PluginDirectory $target.Archive
        $destinationDirectory=Join-Path $InstallRoot $target.Folder
        $pluginPath=Join-Path $destinationDirectory $target.Plugin
        if((Test-Path -LiteralPath $pluginPath -PathType Leaf) -and -not $script:OverwriteExisting){
            try{if((Get-Item -LiteralPath $pluginPath -ErrorAction Stop).Length -gt 0){Write-Log "[LAV MVC] Existing $($target.Folder) plugin is retained; extraction will not overwrite '$pluginPath'." 'OK';continue}}catch{}
            Write-Log "[LAV MVC] Existing $($target.Folder) plugin file is unreadable or empty and will not be overwritten: $pluginPath" 'ERROR'
            return $false
        }
        if(-not (Test-Path -LiteralPath $archivePath -PathType Leaf)){Write-Log "[LAV MVC] Required offline MVC archive is missing: $archivePath" 'ERROR';return $false}
        New-Item -ItemType Directory -Force -Path $destinationDirectory|Out-Null
        $arguments='x -y -o"{0}" "{1}"' -f $destinationDirectory,$archivePath
        try{
            Write-Log "[LAV MVC] Extracting the archived $($target.Folder) MVC payload into the LAV installation folder." 'STEP'
            $process=Start-Process -FilePath $SevenZipPath -ArgumentList $arguments -WorkingDirectory $PluginDirectory -Wait -PassThru -WindowStyle Hidden -ErrorAction Stop
            if([int]$process.ExitCode -ne 0){Write-Log "[LAV MVC] Offline extraction returned exit code $($process.ExitCode)." 'ERROR';return $false}
            if(-not (Test-Path -LiteralPath $pluginPath -PathType Leaf)){Write-Log "[LAV MVC] Extraction returned success but the required plugin is missing: $pluginPath" 'ERROR';return $false}
            if((Get-Item -LiteralPath $pluginPath -ErrorAction Stop).Length -le 0){Write-Log "[LAV MVC] Extracted plugin is empty: $pluginPath" 'ERROR';return $false}
            Write-Log "[LAV MVC] Offline $($target.Folder) plugin extracted and verified: $pluginPath" 'OK'
        }catch{Write-Log "[LAV MVC] Offline $($target.Folder) extraction failed: $($_.Exception.Message)" 'ERROR';return $false}
    }
    return $true
}

function Set-LavRegistryDwords {
    param(
        [Parameter(Mandatory)][Microsoft.Win32.RegistryHive]$Hive,
        [Parameter(Mandatory)][Microsoft.Win32.RegistryView]$View,
        [Parameter(Mandatory)][string]$SubKey,
        [Parameter(Mandatory)][hashtable]$Values,
        [Parameter(Mandatory)][string]$ScopeLabel
    )
    $baseKey=$null;$keyHandle=$null
    try{
        $baseKey=[Microsoft.Win32.RegistryKey]::OpenBaseKey($Hive,$View)
        $keyHandle=$baseKey.CreateSubKey($SubKey)
        if($null -eq $keyHandle){throw "Could not create registry key $SubKey"}
        foreach($name in $Values.Keys){
            $expected=[int]$Values[$name]
            $keyHandle.SetValue([string]$name,$expected,[Microsoft.Win32.RegistryValueKind]::DWord)
            $actual=[int]$keyHandle.GetValue([string]$name,[int]::MinValue)
            if($actual -ne $expected){throw "Registry value '$name' did not retain the requested DWORD."}
        }
        return $true
    }catch{
        Write-Log "[LAV Filters] Could not apply requested preferences in $ScopeLabel ($View) at $SubKey`: $($_.Exception.Message)" 'ERROR'
        return $false
    }finally{
        if($keyHandle){$keyHandle.Dispose()}
        if($baseKey){$baseKey.Dispose()}
    }
}

function Get-LavPreferredD3D11Adapter {
    $bridgeSource=@'
using System;
using System.Collections.Generic;
using System.Runtime.InteropServices;

namespace PhreakHelper {
    [ComImport, Guid("FA40D6E9-4D38-4761-ADD2-71A9EC5FD32F"), InterfaceType(ComInterfaceType.InterfaceIsIUnknown)]
    public interface ILAVVideoSettingsV083 {
        [PreserveSig] int SetRuntimeConfig([MarshalAs(UnmanagedType.Bool)] bool value);
        [PreserveSig] int GetFormatConfiguration(int codec);
        [PreserveSig] int SetFormatConfiguration(int codec, [MarshalAs(UnmanagedType.Bool)] bool enabled);
        [PreserveSig] int SetNumThreads(uint value);
        [PreserveSig] uint GetNumThreads();
        [PreserveSig] int SetStreamAR(uint value);
        [PreserveSig] uint GetStreamAR();
        [PreserveSig] int GetPixelFormat(int format);
        [PreserveSig] int SetPixelFormat(int format, [MarshalAs(UnmanagedType.Bool)] bool enabled);
        [PreserveSig] int SetRGBOutputRange(uint value);
        [PreserveSig] uint GetRGBOutputRange();
        [PreserveSig] int SetDeintFieldOrder(int value);
        [PreserveSig] int GetDeintFieldOrder();
        [PreserveSig] int SetDeintAggressive([MarshalAs(UnmanagedType.Bool)] bool value);
        [PreserveSig] int GetDeintAggressive();
        [PreserveSig] int SetDeintForce([MarshalAs(UnmanagedType.Bool)] bool value);
        [PreserveSig] int GetDeintForce();
        [PreserveSig] uint CheckHWAccelSupport(int value);
        [PreserveSig] int SetHWAccel(int value);
        [PreserveSig] int GetHWAccel();
        [PreserveSig] int SetHWAccelCodec(int codec, [MarshalAs(UnmanagedType.Bool)] bool enabled);
        [PreserveSig] int GetHWAccelCodec(int codec);
        [PreserveSig] int SetHWAccelDeintMode(int value);
        [PreserveSig] int GetHWAccelDeintMode();
        [PreserveSig] int SetHWAccelDeintOutput(int value);
        [PreserveSig] int GetHWAccelDeintOutput();
        [PreserveSig] int SetHWAccelDeintHQ([MarshalAs(UnmanagedType.Bool)] bool value);
        [PreserveSig] int GetHWAccelDeintHQ();
        [PreserveSig] int SetSWDeintMode(int value);
        [PreserveSig] int GetSWDeintMode();
        [PreserveSig] int SetSWDeintOutput(int value);
        [PreserveSig] int GetSWDeintOutput();
        [PreserveSig] int SetDeintTreatAsProgressive([MarshalAs(UnmanagedType.Bool)] bool value);
        [PreserveSig] int GetDeintTreatAsProgressive();
        [PreserveSig] int SetDitherMode(int value);
        [PreserveSig] int GetDitherMode();
        [PreserveSig] int SetUseMSWMV9Decoder([MarshalAs(UnmanagedType.Bool)] bool value);
        [PreserveSig] int GetUseMSWMV9Decoder();
        [PreserveSig] int SetDVDVideoSupport([MarshalAs(UnmanagedType.Bool)] bool value);
        [PreserveSig] int GetDVDVideoSupport();
        [PreserveSig] int SetHWAccelResolutionFlags(uint value);
        [PreserveSig] uint GetHWAccelResolutionFlags();
        [PreserveSig] int SetTrayIcon([MarshalAs(UnmanagedType.Bool)] bool value);
        [PreserveSig] int GetTrayIcon();
        [PreserveSig] int SetDeinterlacingMode(int value);
        [PreserveSig] int GetDeinterlacingMode();
        [PreserveSig] int SetGPUDeviceIndex(uint value);
        [PreserveSig] uint GetHWAccelNumDevices(int hwAccel);
        [PreserveSig] int GetHWAccelDeviceInfo(int hwAccel, uint index, [MarshalAs(UnmanagedType.BStr)] out string name, out uint identifier);
        [PreserveSig] uint GetHWAccelDeviceIndex(int hwAccel, out uint identifier);
        [PreserveSig] int SetHWAccelDeviceIndex(int hwAccel, uint index, uint identifier);
        [PreserveSig] int SetH264MVCDecodingOverride([MarshalAs(UnmanagedType.Bool)] bool enabled);
        [PreserveSig] int SetEnableCCOutputPin([MarshalAs(UnmanagedType.Bool)] bool enabled);
    }

    public sealed class LavD3D11Device {
        public uint Index { get; set; }
        public uint Identifier { get; set; }
        public int RegistryIdentifier { get { return unchecked((int)Identifier); } }
        public string Name { get; set; }
    }

    public static class LavVideoSettingsBridge {
        private static ILAVVideoSettingsV083 CreateSettings() {
            Type filterType = Type.GetTypeFromCLSID(new Guid("EE30215D-164F-4A92-A4EB-9D4C13390F9F"), true);
            return (ILAVVideoSettingsV083)Activator.CreateInstance(filterType);
        }

        public static LavD3D11Device[] GetD3D11Devices() {
            ILAVVideoSettingsV083 settings = CreateSettings();
            try {
                uint count = settings.GetHWAccelNumDevices(6);
                List<LavD3D11Device> devices = new List<LavD3D11Device>();
                for (uint index = 0; index < count; index++) {
                    string name;
                    uint identifier;
                    int hr = settings.GetHWAccelDeviceInfo(6, index, out name, out identifier);
                    if (hr < 0) Marshal.ThrowExceptionForHR(hr);
                    devices.Add(new LavD3D11Device { Index = index, Identifier = identifier, Name = name ?? String.Empty });
                }
                return devices.ToArray();
            } finally {
                if (Marshal.IsComObject(settings)) Marshal.ReleaseComObject(settings);
            }
        }

        public static void SaveD3D11Device(uint index, uint identifier) {
            ILAVVideoSettingsV083 settings = CreateSettings();
            try {
                int hr = settings.SetHWAccelDeviceIndex(6, index, identifier);
                if (hr < 0) Marshal.ThrowExceptionForHR(hr);
            } finally {
                if (Marshal.IsComObject(settings)) Marshal.ReleaseComObject(settings);
            }
        }
    }
}
'@
    try{
        if(-not ('PhreakHelper.LavVideoSettingsBridge' -as [type])){Add-Type -TypeDefinition $bridgeSource -Language CSharp -ErrorAction Stop}
        $devices=@([PhreakHelper.LavVideoSettingsBridge]::GetD3D11Devices())
        if($devices.Count -eq 0){Write-Log '[LAV Video] LAV did not expose a D3D11 adapter for explicit selection; automatic D3D11 device selection will be retained.' 'WARN';return $null}
        $controllers=@()
        try{$controllers=@(Get-CimInstance -ClassName Win32_VideoController -ErrorAction Stop)}catch{Write-Log "[LAV Video] Windows graphics names could not be queried for adapter matching: $($_.Exception.Message)" 'WARN'}
        $ranked=New-Object System.Collections.Generic.List[object]
        foreach($device in $devices){
            $controller=$null
            foreach($candidate in $controllers){
                $lavName=[string]$device.Name;$windowsName=[string]$candidate.Name
                if($lavName -and $windowsName -and ([string]::Equals($lavName,$windowsName,[StringComparison]::OrdinalIgnoreCase) -or $lavName.IndexOf($windowsName,[StringComparison]::OrdinalIgnoreCase) -ge 0 -or $windowsName.IndexOf($lavName,[StringComparison]::OrdinalIgnoreCase) -ge 0)){$controller=$candidate;break}
            }
            $name=[string]$device.Name
            $hardwareId=if($controller){[string]$controller.PNPDeviceID}else{''}
            $adapterRam=[long]0
            if($controller){try{$adapterRam=[long]$controller.AdapterRAM}catch{}}
            $rank=100
            if($hardwareId -match '(?i)VEN_10DE' -or $name -match '(?i)\b(GeForce|Quadro|RTX|GTX)\b'){$rank=400}
            elseif($name -match '(?i)\bIntel\b.*\bArc\b'){$rank=400}
            elseif($name -match '(?i)\bRadeon\b.*\b(RX|Pro)\b'){$rank=380}
            elseif($hardwareId -match '(?i)VEN_1002' -or $name -match '(?i)\b(Radeon|AMD)\b'){$rank=280}
            elseif($hardwareId -match '(?i)VEN_8086' -or $name -match '(?i)\b(Intel|UHD|Iris)\b'){$rank=200}
            if($adapterRam -gt 0){$rank+=[int][Math]::Min(99,[Math]::Floor($adapterRam/536870912))}
            [void]$ranked.Add([pscustomobject]@{Device=$device;Rank=$rank;AdapterRAM=$adapterRam})
        }
        $selected=$ranked|Sort-Object @{Expression='Rank';Descending=$true},@{Expression='AdapterRAM';Descending=$true},@{Expression={$_.Device.Index};Descending=$false}|Select-Object -First 1
        [PhreakHelper.LavVideoSettingsBridge]::SaveD3D11Device([uint32]$selected.Device.Index,[uint32]$selected.Device.Identifier)
        Write-Log "[LAV Video] Selected the preferred LAV D3D11 adapter '$($selected.Device.Name)' (device index $($selected.Device.Index))." 'OK'
        return [pscustomobject]@{Index=[int]$selected.Device.Index;Identifier=[int]$selected.Device.RegistryIdentifier;Name=[string]$selected.Device.Name}
    }catch{Write-Log "[LAV Video] Could not enumerate and save a preferred D3D11 adapter through LAV's settings interface: $($_.Exception.Message). The automatic device selection remains in use." 'WARN';return $null}
}

function Set-LavRequestedCodecPreferences {
    # StreamAR=2 keeps the source-filter aspect ratio when reliable and falls back to the stream aspect ratio when it is not.
    $video=@{StreamAR=2}
    $videoOutput=@{yv12=1;nv12=1;yuy2=1;uyvy=1;ayuv=1;p010=1;p210=1;y410=1;p016=1;p216=1;y416=1;rgb32=1;rgb24=1;v210=1;v410=1;yv16=0;yv24=1;rgb48=1}
    $videoHw=@{HWAccel=5;h264=1;vc1=1;mpeg2=1;mpeg4=1;hevc=1;vp9=1;h264mvc=1;av1=1;HWResFlags=7;HWAccelDeviceD3D11=-1;HWAccelDeviceD3D11Desc=0}
    $audio=@{
        TrayIcon=0;DRCEnabled=0;DRCLevel=100;DTSHDFraming=1;BitstreamingFallback=1;AutoAVSync=1;
        ExpandMono=0;Expand61=1;OutputStandardLayout=1;Output51Legacy=0;AudioDelayEnabled=0;AudioDelay=0;
        Bitstreaming_ac3=1;Bitstreaming_eac3=1;Bitstreaming_truehd=1;Bitstreaming_dts=1;Bitstreaming_dtshd=1;
        SampleFormat_s16=1;SampleFormat_s24=1;SampleFormat_s32=1;SampleFormat_u8=1;SampleFormat_fp32=1;SampleConvertDither=1
    }
    $preferredAdapter=Get-LavPreferredD3D11Adapter
    $adapterSelected=($null -ne $preferredAdapter)
    if($adapterSelected){
        $videoHw['HWAccelDeviceD3D11']=[int]$preferredAdapter.Index
        $videoHw['HWAccelDeviceD3D11Desc']=[int]$preferredAdapter.Identifier
    }else{
        Write-Log '[LAV Video] No explicit adapter could be selected; leaving LAV D3D11 on its automatic device choice (-1) for hardware-specific playback.' 'WARN'
    }
    $views=if([Environment]::Is64BitOperatingSystem){@([Microsoft.Win32.RegistryView]::Registry32,[Microsoft.Win32.RegistryView]::Registry64)}else{@([Microsoft.Win32.RegistryView]::Default)}
    # Explicit adapter selection is a preference where LAV can enumerate devices. An empty
    # list is valid on headless/remote/unsupported paths; registry value -1 preserves LAV auto.
    $allSucceeded=$true
    foreach($hive in @([Microsoft.Win32.RegistryHive]::LocalMachine,[Microsoft.Win32.RegistryHive]::CurrentUser)){
        foreach($view in $views){
            $scopeLabel=if($hive -eq [Microsoft.Win32.RegistryHive]::LocalMachine){'machine default'}else{'current user'}
            if(-not (Set-LavRegistryDwords -Hive $hive -View $view -SubKey 'Software\LAV\Video' -Values $video -ScopeLabel $scopeLabel)){$allSucceeded=$false}
            if(-not (Set-LavRegistryDwords -Hive $hive -View $view -SubKey 'Software\LAV\Video\Output' -Values $videoOutput -ScopeLabel $scopeLabel)){$allSucceeded=$false}
            if(-not (Set-LavRegistryDwords -Hive $hive -View $view -SubKey 'Software\LAV\Video\HWAccel' -Values $videoHw -ScopeLabel $scopeLabel)){$allSucceeded=$false}
            if(-not (Set-LavRegistryDwords -Hive $hive -View $view -SubKey 'Software\LAV\Audio' -Values $audio -ScopeLabel $scopeLabel)){$allSucceeded=$false}
        }
    }
    if($allSucceeded){
        $adapterSummary=if($preferredAdapter){[string]$preferredAdapter.Name}else{'automatic device selection'}
        Write-Log "[LAV Filters] Applied aspect-ratio preservation, all supported video output formats, D3D11 acceleration, SD/HD/UHD, all hardware codec flags, and the screenshot-selected audio settings to machine/current-user 32-bit and 64-bit registry views. D3D11 adapter: $adapterSummary." 'OK'
        Write-Log '[LAV Filters] LAV v0.83 forcibly disables the YV16 output format even when configured.' 'INFO'
    }
    return [bool]$allSucceeded
}

function Get-FreeCodecsDownloadSource {
    param(
        [Parameter(Mandatory)][string]$PageUrl,
        [Parameter(Mandatory)][string]$ProductName,
        [Parameter(Mandatory)][string]$FileNamePattern
    )
    try{
        $response=Invoke-WebRequest -Uri $PageUrl -UseBasicParsing -TimeoutSec 60 -Headers @{'User-Agent'='Mozilla/5.0 (Windows NT 10.0; Win64; x64) Phreak-Helper-v94.20'} -ErrorAction Stop
        $html=[string]$response.Content
        $fileMatch=[regex]::Match($html,$FileNamePattern,[System.Text.RegularExpressions.RegexOptions]::IgnoreCase)
        $downloadLinks=[regex]::Matches($html,'(?is)<a\b[^>]*href\s*=\s*["''](?<href>[^"'']+)["''][^>]*>')
        $chosen='';$distance=[int]::MaxValue
        foreach($link in $downloadLinks){
            $href=[System.Net.WebUtility]::HtmlDecode([string]$link.Groups['href'].Value)
            if($href -match '(?i)download_soft\.php' -or $href -match $FileNamePattern){
                if($href -match $FileNamePattern){$chosen=$href;$distance=0;break}
                if($fileMatch.Success){$candidateDistance=[Math]::Abs([int]$link.Index-[int]$fileMatch.Index);if($candidateDistance -lt $distance){$chosen=$href;$distance=$candidateDistance}}
            }
        }
        if(-not $chosen -or $distance -gt 5000){throw "No Free-Codecs download link was adjacent to the requested current asset pattern '$FileNamePattern'."}
        $absoluteUri=([uri]::new(([uri]$PageUrl),$chosen)).AbsoluteUri
        $version='current'
        if($fileMatch.Success -and $fileMatch.Groups['version'].Success){
            $version=$fileMatch.Groups['version'].Value
        }else{
            $productPattern=[regex]::Escape($ProductName)+'[^0-9]{0,40}(?<version>\d+(?:\.\d+){1,3})'
            $versionMatch=[regex]::Match($html,$productPattern,[System.Text.RegularExpressions.RegexOptions]::IgnoreCase)
            if($versionMatch.Success){$version=$versionMatch.Groups['version'].Value}
        }
        return [pscustomobject]@{Uri=$absoluteUri;Version=$version;PageUrl=$PageUrl;AssetPattern=$FileNamePattern}
    }catch{
        Write-Log "[Free-Codecs] Could not resolve the current $ProductName download from '$PageUrl': $($_.Exception.Message)" 'ERROR'
        return $null
    }
}

function Install-ArchivedFfmpegPackage {
    param([Parameter(Mandatory)][string]$CacheDirectory)
    $zip=@(Get-ChildItem -LiteralPath $CacheDirectory -Recurse -File -Filter '*.zip' -ErrorAction SilentlyContinue|Where-Object{$_.Length -gt 0}|Sort-Object LastWriteTime -Descending|Select-Object -First 1)
    if($zip.Count -eq 0){Write-Log '[FFmpeg] No archived ZIP was available for the in-place install path.' 'ERROR';return $false}
    try{
        $version=Get-OfflineArchiveFileVersion -Path $zip[0].FullName
        if(-not $version){$version='current'}
        $versionSafe=$version -replace '[^A-Za-z0-9._-]','_'
        $installDirectory=Join-Path $env:ProgramFiles (Join-Path 'Phreak Helper\FFmpeg' $versionSafe)
        New-Item -ItemType Directory -Force -Path $installDirectory|Out-Null
        Expand-Archive -LiteralPath $zip[0].FullName -DestinationPath $installDirectory -Force -ErrorAction Stop
        $ffmpegExe=@(Get-ChildItem -LiteralPath $installDirectory -Recurse -File -Filter 'ffmpeg.exe' -ErrorAction SilentlyContinue|Select-Object -First 1)
        if($ffmpegExe.Count -eq 0){throw 'The archived FFmpeg ZIP did not contain ffmpeg.exe.'}
        $binDirectory=[string]$ffmpegExe[0].DirectoryName
        $machinePath=[Environment]::GetEnvironmentVariable('Path','Machine')
        $pathEntries=@($machinePath -split ';'|Where-Object{$_ -and $_ -notmatch '(?i)\\Phreak Helper\\FFmpeg\\'})
        if(@($pathEntries|Where-Object{[string]::Equals([string]$_,$binDirectory,[StringComparison]::OrdinalIgnoreCase)}).Count -eq 0){$pathEntries+=,$binDirectory;[Environment]::SetEnvironmentVariable('Path',($pathEntries -join ';'),'Machine')}
        $env:Path="$binDirectory;$env:Path"
        Write-Log "[FFmpeg] Archived $version package extracted over the Phreak Helper managed copy at $binDirectory. Other FFmpeg installations were left in place." 'OK'
        return $true
    }catch{Write-Log "[FFmpeg] Offline ZIP installation failed: $($_.Exception.Message)" 'ERROR';return $false}
}

function Invoke-ArchivedRendererRegistration {
    param(
        [Parameter(Mandatory)][string]$Label,
        [Parameter(Mandatory)][string]$ArchivePath,
        [Parameter(Mandatory)][string]$InstallRoot,
        [Parameter(Mandatory)][string]$InstallScriptName
    )
    if(-not (Test-Path -LiteralPath $ArchivePath -PathType Leaf)){Write-Log "[$Label] Required offline archive is missing: $ArchivePath" 'ERROR';return $false}
    try{
        New-Item -ItemType Directory -Force -Path $InstallRoot -ErrorAction Stop|Out-Null
        Expand-Archive -LiteralPath $ArchivePath -DestinationPath $InstallRoot -Force -ErrorAction Stop
        $installScript=@(Get-ChildItem -LiteralPath $InstallRoot -Recurse -File -Filter $InstallScriptName -ErrorAction SilentlyContinue|Select-Object -First 1)
        if($installScript.Count -eq 0){throw "The extracted archive does not contain $InstallScriptName."}
        if($script:UnattendedRestartViolation){Write-Log "[$Label] Registration was blocked because an earlier installer reported a restart-suppression violation." 'ERROR';return $false}
        $cmdPath=Join-Path $env:SystemRoot 'System32\cmd.exe'
        $cmdArgs=@('/d','/c',('call "{0}" < NUL' -f [string]$installScript[0].Name))
        $process=Start-Process -FilePath $cmdPath -ArgumentList $cmdArgs -WorkingDirectory ([string]$installScript[0].DirectoryName) -WindowStyle Hidden -PassThru -Wait -ErrorAction Stop
        if([int]$process.ExitCode -ne 0){Write-Log "[$Label] Registration command $InstallScriptName returned exit code $($process.ExitCode). The offline files remain in '$InstallRoot'." 'ERROR';return $false}
        Write-Log "[$Label] Ran $InstallScriptName unattended from the persistent offline folder '$InstallRoot'." 'OK'
        return $true
    }catch{Write-Log "[$Label] Archive extraction or renderer registration failed: $($_.Exception.Message)" 'ERROR';return $false}
}

function Get-MadVRPayloadType {
    param([Parameter(Mandatory)][string]$Path)
    if(-not (Test-Path -LiteralPath $Path -PathType Leaf)){return ''}
    $stream=$null;$reader=$null
    try{
        $stream=[IO.File]::Open($Path,[IO.FileMode]::Open,[IO.FileAccess]::Read,[IO.FileShare]::Read)
        if($stream.Length -lt 4){return ''}
        $reader=New-Object System.IO.BinaryReader($stream)
        $magic=$reader.ReadBytes(4)
        if($magic[0] -eq 0x50 -and $magic[1] -eq 0x4B){
            Add-Type -AssemblyName System.IO.Compression.FileSystem -ErrorAction Stop
            $archive=[IO.Compression.ZipFile]::OpenRead($Path)
            try{
                $names=@($archive.Entries|ForEach-Object{([string]$_.FullName -replace '\\','/')})
                $has32=@($names|Where-Object{$_ -match '(?i)(?:^|/)madVR\.ax$'}).Count -gt 0
                $has64=@($names|Where-Object{$_ -match '(?i)(?:^|/)madVR64\.ax$'}).Count -gt 0
                if($has32 -and $has64){return 'Archive'}
            }finally{$archive.Dispose()}
            return ''
        }
        if($magic[0] -eq 0x4D -and $magic[1] -eq 0x5A){
            $stream.Position=0x3C
            if($stream.Length -lt 0x40){return ''}
            $peOffset=$reader.ReadInt32()
            if($peOffset -lt 0x40 -or $peOffset -gt ($stream.Length-4)){return ''}
            $stream.Position=$peOffset
            $signature=$reader.ReadBytes(4)
            if($signature.Length -eq 4 -and [BitConverter]::ToString($signature) -eq '50-45-00-00'){return 'Installer'}
        }
        return ''
    }catch{return ''}
    finally{if($reader){$reader.Dispose()}elseif($stream){$stream.Dispose()}}
}

function Install-MadVRArchive {
    param([Parameter(Mandatory)][string]$ArchivePath,[Parameter(Mandatory)][string]$Version)
    if((Get-MadVRPayloadType -Path $ArchivePath) -ne 'Archive'){
        Write-Log "[madVR] The Free-Codecs payload at '$ArchivePath' is neither a valid PE installer nor a renderer archive." 'ERROR'
        return $false
    }
    $sourceRoot=Join-Path (Split-Path -Parent $ArchivePath) 'Installed madVR (default settings)'
    $installRoot=Join-Path -Path ([Environment]::GetFolderPath([Environment+SpecialFolder]::ProgramFiles)) -ChildPath 'madVR'
    $archiveForExpansion=$ArchivePath
    $temporaryZip=''
    try{
        New-Item -ItemType Directory -Force -Path $sourceRoot,$installRoot -ErrorAction Stop|Out-Null
        # Windows PowerShell 5.1 requires a .zip extension even when the bytes
        # are valid ZIP data. Free-Codecs currently names this ZIP payload .exe.
        # Use a hash-checked temp copy so the pinned offline file is untouched.
        if([IO.Path]::GetExtension($ArchivePath) -ine '.zip'){
            $temporaryZip=Join-Path ([IO.Path]::GetTempPath()) ('madvr-'+[guid]::NewGuid().ToString('N')+'.zip')
            Copy-Item -LiteralPath $ArchivePath -Destination $temporaryZip -ErrorAction Stop
            $sourceHash=(Get-FileHash -LiteralPath $ArchivePath -Algorithm SHA256 -ErrorAction Stop).Hash
            $copyHash=(Get-FileHash -LiteralPath $temporaryZip -Algorithm SHA256 -ErrorAction Stop).Hash
            if($sourceHash -ne $copyHash){throw 'The temporary ZIP copy did not match the pinned offline payload hash.'}
            $archiveForExpansion=$temporaryZip
        }
        Expand-Archive -LiteralPath $archiveForExpansion -DestinationPath $sourceRoot -Force -ErrorAction Stop
        $modules=@('madVR.ax','madVR64.ax','madHcNet32.dll','madHcNet64.dll','mvrSettings32.dll','mvrSettings64.dll')
        foreach($name in $modules){
            $source=@(Get-ChildItem -LiteralPath $sourceRoot -Recurse -File -Filter $name -ErrorAction SilentlyContinue|Select-Object -First 1)
            if($source.Count -eq 0){throw "The renderer archive is missing required package file $name."}
            Copy-Item -LiteralPath $source[0].FullName -Destination (Join-Path $installRoot $name) -Force -ErrorAction Stop
        }
        $license=@(Get-ChildItem -LiteralPath $sourceRoot -Recurse -File -Filter 'license.pdf' -ErrorAction SilentlyContinue|Select-Object -First 1)
        if($license.Count -gt 0){Copy-Item -LiteralPath $license[0].FullName -Destination (Join-Path $installRoot 'license.pdf') -Force -ErrorAction Stop}
        $registerActions=@()
        if([Environment]::Is64BitOperatingSystem){
            $registerActions+=,[pscustomobject]@{Tool=(Join-Path $env:SystemRoot 'System32\regsvr32.exe');Module=(Join-Path $installRoot 'madVR64.ax')}
            $registerActions+=,[pscustomobject]@{Tool=(Join-Path $env:SystemRoot 'SysWOW64\regsvr32.exe');Module=(Join-Path $installRoot 'madVR.ax')}
        }else{$registerActions+=,[pscustomobject]@{Tool=(Join-Path $env:SystemRoot 'System32\regsvr32.exe');Module=(Join-Path $installRoot 'madVR.ax')}}
        foreach($action in $registerActions){
            if(-not (Test-Path -LiteralPath $action.Tool -PathType Leaf) -or -not (Test-Path -LiteralPath $action.Module -PathType Leaf)){throw "Required registration file is missing: $($action.Module)."}
            $process=Start-Process -FilePath $action.Tool -ArgumentList ('/s "{0}"' -f $action.Module) -WindowStyle Hidden -PassThru -Wait -ErrorAction Stop
            if([int]$process.ExitCode -ne 0){throw "regsvr32 returned exit code $($process.ExitCode) for $($action.Module)."}
        }
        $registered=Get-MadVRRegisteredFilter
        if(-not $registered -or ([IO.Path]::GetFullPath([string]$registered.Path) -ine [IO.Path]::GetFullPath((Join-Path $installRoot 'madVR64.ax')) -and [IO.Path]::GetFullPath([string]$registered.Path) -ine [IO.Path]::GetFullPath((Join-Path $installRoot 'madVR.ax')))){throw 'The registered filter does not point to the managed madVR installation.'}
        Write-Log "[madVR] Installed Free-Codecs build $Version from its cached ZIP payload to '$installRoot' and verified DirectShow registration. Default settings were retained; madHcCtrl.exe was not launched, so no tray tool was started." 'OK'
        return $true
    }catch{Write-Log "[madVR] ZIP installation or registration failed: $($_.Exception.Message)" 'ERROR';return $false}
    finally{if($temporaryZip -and (Test-Path -LiteralPath $temporaryZip -PathType Leaf)){Remove-Item -LiteralPath $temporaryZip -Force -ErrorAction SilentlyContinue}}
}

function Get-MadVRRegisteredFilter {
    $views=if([Environment]::Is64BitOperatingSystem){@([Microsoft.Win32.RegistryView]::Registry64,[Microsoft.Win32.RegistryView]::Registry32)}else{@([Microsoft.Win32.RegistryView]::Default)}
    foreach($hive in @([Microsoft.Win32.RegistryHive]::LocalMachine,[Microsoft.Win32.RegistryHive]::CurrentUser)){
        foreach($view in $views){
            $base=$null;$clsidRoot=$null
            try{
                $base=[Microsoft.Win32.RegistryKey]::OpenBaseKey($hive,$view)
                $clsidRoot=$base.OpenSubKey('Software\Classes\CLSID')
                if(-not $clsidRoot){continue}
                foreach($clsid in $clsidRoot.GetSubKeyNames()){
                    $inproc=$null
                    try{
                        $inproc=$clsidRoot.OpenSubKey(($clsid+'\InprocServer32'))
                        if(-not $inproc){continue}
                        $module=[string]$inproc.GetValue('')
                        if($module -notmatch '(?i)madVR(?:64)?\.ax\s*$'){continue}
                        $modulePath=[Environment]::ExpandEnvironmentVariables($module.Trim().Trim('"'))
                        if(Test-Path -LiteralPath $modulePath -PathType Leaf){return [pscustomobject]@{Path=$modulePath;RegistryView=[string]$view;Hive=[string]$hive}}
                    }catch{}finally{if($inproc){$inproc.Dispose()}}
                }
            }catch{}finally{if($clsidRoot){$clsidRoot.Dispose()};if($base){$base.Dispose()}}
        }
    }
    return $null
}

function Get-PotPlayerFreshPreferenceWindow {
    param([Parameter(Mandatory)]$Window)
    try{
        $handle=[IntPtr]$Window.Current.NativeWindowHandle
        if($handle -ne [IntPtr]::Zero){
            $fresh=[System.Windows.Automation.AutomationElement]::FromHandle($handle)
            if([string]$fresh.Current.Name -match '(?i)Preferences'){return $fresh}
        }
    }catch{}
    return $Window
}

function Test-PotPlayerPreferenceCategoryVisible {
    param([Parameter(Mandatory)]$Window,[Parameter(Mandatory)][string]$Name)
    $Window=Get-PotPlayerFreshPreferenceWindow -Window $Window
    $expected=switch -Regex ($Name){
        '^(?i:Video)$' {@('Video','Pixel Shaders','3D Mode','Colorspaces','Resize','Deinterlacing','Extend/Crop')}
        '^(?i:Audio)$' {@('Audio','Volume Control','Equalizer','Normalizer/Freeverb','Crystality/Noise Reduction','Language/Sync/Other')}
        default {@()}
    }
    if($expected.Count -eq 0){return $false}
    try{
        $condition=New-Object System.Windows.Automation.PropertyCondition([System.Windows.Automation.AutomationElement]::ControlTypeProperty,[System.Windows.Automation.ControlType]::TabItem)
        $tabs=$Window.FindAll([System.Windows.Automation.TreeScope]::Descendants,$condition)
        foreach($tab in $tabs){if($expected -contains ([string]$tab.Current.Name).Trim()){return $true}}
    }catch{}
    # Owner-drawn PotPlayer pages may expose their controls but not the tab strip.
    $markers=if($Name -ieq 'Video'){@('Video Renderer','Surface Format','D3D11 GPU Super Resolution')}else{@('Audio Renderer','Pass-through Renderer','Sample rate')}
    try{
        $all=$Window.FindAll([System.Windows.Automation.TreeScope]::Descendants,[System.Windows.Automation.Condition]::TrueCondition)
        foreach($element in $all){if($markers -contains ([string]$element.Current.Name).Trim() -and -not $element.Current.IsOffscreen){return $true}}
    }catch{}
    return $false
}

function Get-PotPlayerUiCheckboxState {
    param([Parameter(Mandatory)]$Window,[Parameter(Mandatory)][string]$Name)
    $Window=Get-PotPlayerFreshPreferenceWindow -Window $Window
    try{
        $condition=New-Object System.Windows.Automation.PropertyCondition([System.Windows.Automation.AutomationElement]::ControlTypeProperty,[System.Windows.Automation.ControlType]::CheckBox)
        $checks=$Window.FindAll([System.Windows.Automation.TreeScope]::Descendants,$condition)
        $check=@($checks|Where-Object{[string]::Equals(([string]$_.Current.Name).Trim(),$Name,[StringComparison]::OrdinalIgnoreCase)}|Select-Object -First 1)
        if($check.Count -eq 0){return ''}
        $toggle=$check[0].GetCurrentPattern([System.Windows.Automation.TogglePattern]::Pattern)
        return [string]$toggle.Current.ToggleState
    }catch{return ''}
}

function Set-PotPlayerUiCheckbox {
    param([Parameter(Mandatory)]$Window,[Parameter(Mandatory)][string]$Name,[Parameter(Mandatory)][string]$DesiredState,[switch]$Optional)
    $Window=Get-PotPlayerFreshPreferenceWindow -Window $Window
    $checkType=[System.Windows.Automation.ControlType]::CheckBox
    $typeCondition=New-Object System.Windows.Automation.PropertyCondition([System.Windows.Automation.AutomationElement]::ControlTypeProperty,$checkType)
    $checks=$Window.FindAll([System.Windows.Automation.TreeScope]::Descendants,$typeCondition)
    $checkNamePattern=if($Name.EndsWith('*')){'(?i)^\s*'+[regex]::Escape($Name.Substring(0,$Name.Length-1))}else{'(?i)^\s*'+[regex]::Escape($Name)+'\s*$'}
    $matches=@($checks|Where-Object{[string]$_.Current.Name -match $checkNamePattern})
    if($matches.Count -eq 0){
        if($Optional){Write-Log "[PotPlayer] Optional control '$Name' is not present in this build/device; it was skipped." 'INFO';return $true}
        Write-Log "[PotPlayer] Required checkbox '$Name' was not exposed by the preferences window." 'WARN';return $false
    }
    $allOk=$true
    foreach($element in $matches){
        try{
            $toggle=$element.GetCurrentPattern([System.Windows.Automation.TogglePattern]::Pattern)
            if(-not $element.Current.IsEnabled){
                if($Optional){Write-Log "[PotPlayer] Optional checkbox '$Name' is disabled on this renderer/device; it was skipped." 'INFO'}
                elseif($DesiredState -eq 'Indeterminate' -and $toggle.Current.ToggleState -eq [System.Windows.Automation.ToggleState]::Indeterminate){Write-Log "[PotPlayer] '$Name' is already in the requested indeterminate state." 'OK'}
                else{Write-Log "[PotPlayer] Checkbox '$Name' is disabled and could not be changed." 'WARN';$allOk=$false}
                continue
            }
            $desired= switch($DesiredState){'On'{[System.Windows.Automation.ToggleState]::On}'Off'{[System.Windows.Automation.ToggleState]::Off}default{[System.Windows.Automation.ToggleState]::Indeterminate}}
            for($attempt=0;$attempt -lt 3 -and $toggle.Current.ToggleState -ne $desired;$attempt++){$toggle.Toggle()}
            if($toggle.Current.ToggleState -ne $desired){Write-Log "[PotPlayer] Checkbox '$Name' did not reach the requested $DesiredState state." 'WARN';$allOk=$false}
        }catch{Write-Log "[PotPlayer] Could not set checkbox '$Name': $($_.Exception.Message)" 'WARN';$allOk=$false}
    }
    return $allOk
}

function Set-PotPlayerUiCombo {
    param([Parameter(Mandatory)]$Window,[Parameter(Mandatory)][string]$Label,[Parameter(Mandatory)][string]$Value,[ValidateRange(0,5)][int]$LabelComboOffset=0,[switch]$Optional)
    $Window=Get-PotPlayerFreshPreferenceWindow -Window $Window
    $textType=[System.Windows.Automation.ControlType]::Text
    $comboType=[System.Windows.Automation.ControlType]::ComboBox
    $textCondition=New-Object System.Windows.Automation.PropertyCondition([System.Windows.Automation.AutomationElement]::ControlTypeProperty,$textType)
    $comboCondition=New-Object System.Windows.Automation.PropertyCondition([System.Windows.Automation.AutomationElement]::ControlTypeProperty,$comboType)
    $texts=$Window.FindAll([System.Windows.Automation.TreeScope]::Descendants,$textCondition)
    $combos=$Window.FindAll([System.Windows.Automation.TreeScope]::Descendants,$comboCondition)
    $labelElement=@($texts|Where-Object{[string]$_.Current.Name -match ('(?i)^\s*'+[regex]::Escape($Label)+'\s*:?[ \t]*$')}|Select-Object -First 1)
    $combo=$null
    if($labelElement.Count -gt 0 -and $combos.Count -gt 0){
        $labelRect=$labelElement[0].Current.BoundingRectangle
        if($LabelComboOffset -gt 0){
            $sameRow=@($combos|Where-Object{$r=$_.Current.BoundingRectangle;([Math]::Abs([double]($r.Top-$labelRect.Top)) -le 18) -and ([double]$r.Left -ge ([double]$labelRect.Right-8))}|Sort-Object{[double]$_.Current.BoundingRectangle.Left})
            if($sameRow.Count -gt $LabelComboOffset){$combo=$sameRow[$LabelComboOffset]}
        }
        if(-not $combo){$ranked=@($combos|ForEach-Object{$r=$_.Current.BoundingRectangle;[pscustomobject]@{Element=$_;Distance=([Math]::Abs([double]($r.Top-$labelRect.Top))*4)+[Math]::Abs([double]($r.Left-$labelRect.Right))}}|Sort-Object Distance);if($ranked.Count -gt 0 -and $ranked[0].Distance -lt 220){$combo=$ranked[0].Element}}
    }
    if(-not $combo){
        $combo=@($combos|Where-Object{[string]$_.Current.Name -match ('(?i)'+[regex]::Escape($Value))}|Select-Object -First 1)
        if($combo.Count -gt 0){$combo=$combo[0]}else{$combo=$null}
    }
    if(-not $combo){if($Optional){Write-Log "[PotPlayer] Optional dropdown '$Label' is not present; skipped '$Value'." 'INFO';return $true};Write-Log "[PotPlayer] Required dropdown '$Label' was not exposed by the preferences window." 'WARN';return $false}
    try{
        $current=[string]$combo.Current.Name
        if($current -match ('(?i)'+[regex]::Escape($Value))){return $true}
        try{$expand=$combo.GetCurrentPattern([System.Windows.Automation.ExpandCollapsePattern]::Pattern);$expand.Expand()}catch{}
        Start-Sleep -Milliseconds 150
        $listItemType=[System.Windows.Automation.ControlType]::ListItem
        $itemCondition=New-Object System.Windows.Automation.PropertyCondition([System.Windows.Automation.AutomationElement]::ControlTypeProperty,$listItemType)
        $items=$Window.FindAll([System.Windows.Automation.TreeScope]::Descendants,$itemCondition)
        $item=@($items|Where-Object{[string]$_.Current.Name -match ('(?i)^\s*'+[regex]::Escape($Value)+'\s*$|'+[regex]::Escape($Value))}|Select-Object -First 1)
        if($item.Count -gt 0){
            try{$item[0].GetCurrentPattern([System.Windows.Automation.SelectionItemPattern]::Pattern).Select()}catch{$item[0].SetFocus();$shell=New-Object -ComObject WScript.Shell;try{$shell.SendKeys('{ENTER}')}finally{[void][Runtime.InteropServices.Marshal]::ReleaseComObject($shell)}}
        }else{
            $combo.SetFocus();$shell=New-Object -ComObject WScript.Shell
            try{$shell.SendKeys('%{DOWN}');Start-Sleep -Milliseconds 100;$shell.SendKeys($Value);$shell.SendKeys('{ENTER}')}finally{[void][Runtime.InteropServices.Marshal]::ReleaseComObject($shell)}
        }
        try{$expand.Collapse()}catch{}
        Start-Sleep -Milliseconds 100
        $after=[string]$combo.Current.Name
        if($after -match ('(?i)'+[regex]::Escape($Value))){return $true}
        $selected=$null
        try{$selection=$combo.GetCurrentPattern([System.Windows.Automation.SelectionPattern]::Pattern).Current.GetSelection();if($selection.Count -gt 0){$selected=[string]$selection[0].Current.Name}}catch{}
        if($selected -and $selected -match ('(?i)'+[regex]::Escape($Value))){return $true}
        if($Optional){Write-Log "[PotPlayer] Optional dropdown '$Label' did not confirm '$Value' (reported '$after'); it was left at its supported value." 'INFO';return $true}
        Write-Log "[PotPlayer] Dropdown '$Label' did not confirm '$Value' (reported '$after')." 'WARN';return $false
    }catch{if($Optional){Write-Log "[PotPlayer] Optional dropdown '$Label' could not be changed: $($_.Exception.Message)" 'INFO';return $true};Write-Log "[PotPlayer] Could not set dropdown '$Label' to '$Value': $($_.Exception.Message)" 'WARN';return $false}
}

function Set-PotPlayerUiRangeValue {
    param([Parameter(Mandatory)]$Window,[Parameter(Mandatory)][string]$Label,[Parameter(Mandatory)][double]$Value,[switch]$Optional)
    $Window=Get-PotPlayerFreshPreferenceWindow -Window $Window
    $textType=[System.Windows.Automation.ControlType]::Text
    $textCondition=New-Object System.Windows.Automation.PropertyCondition([System.Windows.Automation.AutomationElement]::ControlTypeProperty,$textType)
    $texts=$Window.FindAll([System.Windows.Automation.TreeScope]::Descendants,$textCondition)
    $labelElement=@($texts|Where-Object{[string]$_.Current.Name -match ('(?i)^\s*'+[regex]::Escape($Label)+'\s*:?[ \t]*$')}|Select-Object -First 1)
    $rangeCandidates=New-Object System.Collections.Generic.List[object]
    $all=$Window.FindAll([System.Windows.Automation.TreeScope]::Descendants,[System.Windows.Automation.Condition]::TrueCondition)
    foreach($element in $all){try{$pattern=$element.GetCurrentPattern([System.Windows.Automation.RangeValuePattern]::Pattern);$rect=$element.Current.BoundingRectangle;[void]$rangeCandidates.Add([pscustomobject]@{Element=$element;Pattern=$pattern;Rect=$rect})}catch{}}
    $target=$null
    if($labelElement.Count -gt 0 -and $rangeCandidates.Count -gt 0){
        $labelRect=$labelElement[0].Current.BoundingRectangle
        $ranked=@($rangeCandidates|ForEach-Object{$distance=([Math]::Abs([double]($_.Rect.Top-$labelRect.Top))*4)+[Math]::Abs([double]($_.Rect.Left-$labelRect.Right));[pscustomobject]@{Candidate=$_;Distance=$distance}}|Sort-Object Distance)
        if($ranked.Count -gt 0 -and $ranked[0].Distance -lt 320){$target=$ranked[0].Candidate}
    }
    if(-not $target){if($Optional){Write-Log "[PotPlayer] Optional range '$Label' is not exposed; skipped value $Value." 'INFO';return $true};Write-Log "[PotPlayer] Required range '$Label' was not exposed by the preferences window." 'WARN';return $false}
    try{
        if($target.Pattern.Current.IsReadOnly){throw 'The range is read-only.'}
        $minimum=[double]$target.Pattern.Current.Minimum;$maximum=[double]$target.Pattern.Current.Maximum
        if($Value -lt $minimum -or $Value -gt $maximum){throw "Requested value $Value is outside the supported range $minimum-$maximum."}
        $target.Pattern.SetValue($Value);Start-Sleep -Milliseconds 100
        $actual=[double]$target.Pattern.Current.Value
        if([Math]::Abs($actual-$Value) -le 0.01){return $true}
        throw "The control reported $actual after setting $Value."
    }catch{if($Optional){Write-Log "[PotPlayer] Optional range '$Label' could not be set: $($_.Exception.Message)" 'INFO';return $true};Write-Log "[PotPlayer] Could not set required range '$Label' to ${Value}: $($_.Exception.Message)" 'WARN';return $false}
}

function Set-PotPlayerUiTab {
    param([Parameter(Mandatory)]$Window,[Parameter(Mandatory)][string]$Name)
    $Window=Get-PotPlayerFreshPreferenceWindow -Window $Window
    $tabType=[System.Windows.Automation.ControlType]::TabItem
    $condition=New-Object System.Windows.Automation.PropertyCondition([System.Windows.Automation.AutomationElement]::ControlTypeProperty,$tabType)
    $tabs=$Window.FindAll([System.Windows.Automation.TreeScope]::Descendants,$condition)
    $tab=@($tabs|Where-Object{[string]$_.Current.Name -match ('(?i)^\s*'+[regex]::Escape($Name)+'\s*$')}|Select-Object -First 1)
    if($tab.Count -eq 0){
        # Owner-drawn tabs on some PotPlayer builds are absent from UIA. Try the
        # native Ctrl+Tab route, then require a visible page-specific control.
        $tabIndex=switch -Regex ($Name){'^(?i:Video|Audio)$'{0}'^(?i:Pixel Shaders)$'{1}'^(?i:3D Mode)$'{2}'^(?i:Colorspaces)$'{3}default{-1}}
        if($tabIndex -ge 0){
            try{
                $Window.SetFocus();$shell=New-Object -ComObject WScript.Shell
                try{for($i=0;$i -lt $tabIndex;$i++){$shell.SendKeys('^{TAB}');Start-Sleep -Milliseconds 100}}finally{[void][Runtime.InteropServices.Marshal]::ReleaseComObject($shell)}
                Start-Sleep -Milliseconds 350
                $marker=switch -Regex ($Name){'^(?i:Video)$'{'Video Renderer'}'^(?i:Pixel Shaders)$'{'Enable Display ICC Color Gamut Correction'}'^(?i:3D Mode)$'{'Output Mode'}'^(?i:Colorspaces)$'{'Output color space'}'^(?i:Audio)$'{'Audio Renderer'}}
                $all=$Window.FindAll([System.Windows.Automation.TreeScope]::Descendants,[System.Windows.Automation.Condition]::TrueCondition)
                foreach($element in $all){if([string]$element.Current.Name -match ('(?i)^\s*'+[regex]::Escape($marker)+'\s*:?[ \t]*$') -and -not $element.Current.IsOffscreen){Write-Log "[PotPlayer] Selected '$Name' with the keyboard tab fallback and confirmed its page control." 'OK';return $true}}
            }catch{}
        }
        Write-Log "[PotPlayer] Preferences tab '$Name' is not exposed as an accessible tab and the keyboard fallback could not verify its page." 'WARN';return $false
    }
    try{$tab[0].GetCurrentPattern([System.Windows.Automation.SelectionItemPattern]::Pattern).Select();Start-Sleep -Milliseconds 350;return $true}catch{Write-Log "[PotPlayer] Could not select preferences tab '$Name': $($_.Exception.Message)" 'WARN';return $false}
}

function Select-PotPlayerPreferenceCategory {
    param([Parameter(Mandatory)]$Window,[Parameter(Mandatory)][string]$Name)
    $Window=Get-PotPlayerFreshPreferenceWindow -Window $Window
    $condition=[System.Windows.Automation.Condition]::TrueCondition
    try{$elements=$Window.FindAll([System.Windows.Automation.TreeScope]::Descendants,$condition)}catch{return $false}
    $candidates=@($elements|Where-Object{
        try{[string]::Equals(([string]$_.Current.Name).Trim(),$Name,[StringComparison]::OrdinalIgnoreCase) -and $_.Current.ControlType -eq [System.Windows.Automation.ControlType]::TreeItem}catch{$false}
    })
    if($candidates.Count -eq 0){$candidates=@($elements|Where-Object{try{[string]::Equals(([string]$_.Current.Name).Trim(),$Name,[StringComparison]::OrdinalIgnoreCase) -and $_.Current.ControlType -ne [System.Windows.Automation.ControlType]::TabItem}catch{$false}})}
    if($candidates.Count -eq 0){Write-Log "[PotPlayer] The '$Name' category is not exposed as a named UI Automation control; trying verified keyboard navigation." 'WARN'}
    foreach($candidate in $candidates){
        foreach($patternType in @([System.Windows.Automation.SelectionItemPattern]::Pattern,[System.Windows.Automation.InvokePattern]::Pattern)){
            try{
                $pattern=$candidate.GetCurrentPattern($patternType)
                if($patternType -eq [System.Windows.Automation.SelectionItemPattern]::Pattern){$pattern.Select()}else{$pattern.Invoke()}
                $deadline=(Get-Date).AddSeconds(8)
                do{Start-Sleep -Milliseconds 250;if(Test-PotPlayerPreferenceCategoryVisible -Window $Window -Name $Name){return $true}}while((Get-Date) -lt $deadline)
            }catch{}
        }
        try{
            $candidate.SetFocus();$shell=New-Object -ComObject WScript.Shell;$shell.SendKeys('{ENTER}')
            $deadline=(Get-Date).AddSeconds(5)
            do{Start-Sleep -Milliseconds 250;if(Test-PotPlayerPreferenceCategoryVisible -Window $Window -Name $Name){return $true}}while((Get-Date) -lt $deadline)
        }catch{}
        try{
            $bounds=$candidate.Current.BoundingRectangle
            if($bounds.Width -gt 1 -and $bounds.Height -gt 1){
                if(-not ('PhreakHelperUiMouse' -as [type])){Add-Type -TypeDefinition 'using System.Runtime.InteropServices; public static class PhreakHelperUiMouse { [DllImport("user32.dll")] private static extern bool SetCursorPos(int x,int y); [DllImport("user32.dll")] private static extern void mouse_event(uint flags,uint dx,uint dy,uint data,System.UIntPtr extra); public static void Click(int x,int y){SetCursorPos(x,y);mouse_event(2,0,0,0,System.UIntPtr.Zero);mouse_event(4,0,0,0,System.UIntPtr.Zero);} }' -ErrorAction Stop}
                [PhreakHelperUiMouse]::Click([int]($bounds.Left+$bounds.Width/2),[int]($bounds.Top+$bounds.Height/2))
                $deadline=(Get-Date).AddSeconds(5)
                do{Start-Sleep -Milliseconds 250;if(Test-PotPlayerPreferenceCategoryVisible -Window $Window -Name $Name){return $true}}while((Get-Date) -lt $deadline)
            }
        }catch{}
    }
    try{
        $shell=New-Object -ComObject WScript.Shell
        $tree=@($elements|Where-Object{try{$_.Current.ControlType -eq [System.Windows.Automation.ControlType]::Tree}catch{$false}}|Select-Object -First 1)
        if($tree.Count -gt 0){
            $downCount=if($Name -ieq 'Video'){5}elseif($Name -ieq 'Audio'){6}else{-1}
            if($downCount -ge 0){
                $tree[0].SetFocus();$shell=New-Object -ComObject WScript.Shell;$shell.SendKeys('{HOME}')
                for($i=0;$i -lt $downCount;$i++){$shell.SendKeys('{DOWN}')}
                $shell.SendKeys('{ENTER}')
                $deadline=(Get-Date).AddSeconds(8)
                do{Start-Sleep -Milliseconds 250;if(Test-PotPlayerPreferenceCategoryVisible -Window $Window -Name $Name){return $true}}while((Get-Date) -lt $deadline)
            }
        }
        $general=@($elements|Where-Object{try{[string]::Equals(([string]$_.Current.Name).Trim(),'General',[StringComparison]::OrdinalIgnoreCase) -and $_.Current.ControlType -ne [System.Windows.Automation.ControlType]::TabItem -and $_.Current.IsKeyboardFocusable}catch{$false}}|Select-Object -First 1)
        if($general.Count -gt 0){
            $downCount=if($Name -ieq 'Video'){5}elseif($Name -ieq 'Audio'){6}else{-1}
            if($downCount -ge 0){$general[0].SetFocus();$shell=New-Object -ComObject WScript.Shell;$shell.SendKeys('{HOME}');for($i=0;$i -lt $downCount;$i++){$shell.SendKeys('{DOWN}')};$shell.SendKeys('{ENTER}');$deadline=(Get-Date).AddSeconds(8);do{Start-Sleep -Milliseconds 250;if(Test-PotPlayerPreferenceCategoryVisible -Window $Window -Name $Name){return $true}}while((Get-Date) -lt $deadline)}
        }
        # Some releases expose neither a Tree nor named category rows. From the
        # dialog root, two Tab presses move past the preset and search fields to
        # the left navigation list; Video and Audio are rows five and six.
        $categoryIndex=if($Name -ieq 'Video'){5}elseif($Name -ieq 'Audio'){6}else{-1}
        if($categoryIndex -ge 0){
            $Window.SetFocus();$shell=New-Object -ComObject WScript.Shell;$shell.SendKeys('{TAB}{TAB}{HOME}')
            for($i=0;$i -lt $categoryIndex;$i++){$shell.SendKeys('{DOWN}')}
            $shell.SendKeys('{ENTER}')
            $deadline=(Get-Date).AddSeconds(8)
            do{Start-Sleep -Milliseconds 250;if(Test-PotPlayerPreferenceCategoryVisible -Window $Window -Name $Name){Write-Log "[PotPlayer] Selected the '$Name' category through the owner-drawn keyboard fallback." 'OK';return $true}}while((Get-Date) -lt $deadline)
        }
    }catch{}
    Write-Log "[PotPlayer] Could not activate the '$Name' preferences category through any exposed control." 'WARN'
    return $false
}

function Get-PotPlayerPreferredGraphicsName {
    try{
        $adapters=@(Get-CimInstance Win32_VideoController -ErrorAction Stop|Where-Object{[string]$_.Name -and [string]$_.Name -notmatch '(?i)Microsoft Basic Display|Remote Display'}|ForEach-Object{
            $name=[string]$_.Name;$ram=[long]0;try{$ram=[long]$_.AdapterRAM}catch{}
            $rank=if($name -match '(?i)\b(GeForce|RTX|GTX|Quadro|Radeon RX|Radeon Pro|Arc)\b'){400}elseif($name -match '(?i)Radeon|AMD'){300}elseif($name -match '(?i)Intel|UHD|Iris'){200}else{100}
            [pscustomobject]@{Name=$name;Rank=$rank;Ram=$ram}
        })
        $chosen=$adapters|Sort-Object @{Expression='Rank';Descending=$true},@{Expression='Ram';Descending=$true}|Select-Object -First 1
        if($chosen){return [string]$chosen.Name}
    }catch{}
    return ''
}

function Set-WindowsSpeakerPlaybackFormatsToMaximum {
    if($script:UnattendedRestartViolation){Write-Log '[Windows Sound] Playback format automation was blocked because an earlier installer reported a restart-suppression violation.' 'ERROR';return $false}
    try{Add-Type -AssemblyName UIAutomationClient -ErrorAction Stop;Add-Type -AssemblyName UIAutomationTypes -ErrorAction Stop}catch{Write-Log "[Windows Sound] Windows UI Automation is unavailable: $($_.Exception.Message)" 'ERROR';return $false}
    $controlPath=Join-Path $env:SystemRoot 'System32\control.exe'
    $soundWindow=$null;$ownedDialog=$false;$allOk=$true
    try{
        $root=[System.Windows.Automation.AutomationElement]::RootElement
        $trueCondition=[System.Windows.Automation.Condition]::TrueCondition
        $soundWindows=@($root.FindAll([System.Windows.Automation.TreeScope]::Children,$trueCondition)|Where-Object{[string]$_.Current.Name -match '(?i)^Sound$'})
        if($soundWindows.Count -eq 0){
            if(-not (Test-Path -LiteralPath $controlPath -PathType Leaf)){throw 'Windows Control Panel executable was not found.'}
            Start-Process -FilePath $controlPath -ArgumentList 'mmsys.cpl,,0' -ErrorAction Stop|Out-Null
            $ownedDialog=$true
            $deadline=(Get-Date).AddSeconds(20)
            do{$soundWindows=@($root.FindAll([System.Windows.Automation.TreeScope]::Children,$trueCondition)|Where-Object{[string]$_.Current.Name -match '(?i)^Sound$'});if($soundWindows.Count -gt 0){break};Start-Sleep -Milliseconds 250}while((Get-Date) -lt $deadline)
        }
        if($soundWindows.Count -eq 0){throw 'The classic Control Panel Sound window did not open.'}
        $soundWindow=$soundWindows[0]
        $tabType=[System.Windows.Automation.ControlType]::TabItem
        $tabCondition=New-Object System.Windows.Automation.PropertyCondition([System.Windows.Automation.AutomationElement]::ControlTypeProperty,$tabType)
        $tabs=$soundWindow.FindAll([System.Windows.Automation.TreeScope]::Descendants,$tabCondition)
        $playbackTab=@($tabs|Where-Object{[string]$_.Current.Name -match '(?i)^Playback$'}|Select-Object -First 1)
        if($playbackTab.Count -gt 0){
            try{$playbackTab[0].GetCurrentPattern([System.Windows.Automation.SelectionItemPattern]::Pattern).Select();Start-Sleep -Milliseconds 150}catch{Write-Log '[Windows Sound] The Playback tab item was visible but could not be selected; checking the visible speaker list.' 'WARN'}
        }else{
            Write-Log '[Windows Sound] Playback tab was not exposed by UI Automation; Control Panel was opened directly on its Playback page and visible speaker endpoints will still be processed.' 'WARN'
        }
        $listType=[System.Windows.Automation.ControlType]::ListItem
        $listCondition=New-Object System.Windows.Automation.PropertyCondition([System.Windows.Automation.AutomationElement]::ControlTypeProperty,$listType)
        $playbackItems=$soundWindow.FindAll([System.Windows.Automation.TreeScope]::Descendants,$listCondition)
        $speakerItems=@($playbackItems|Where-Object{[string]$_.Current.Name -match '(?i)^\s*Speakers\b' -and [string]$_.Current.Name -notmatch '(?i)Headphones'}|Sort-Object{[string]$_.Current.Name})
        if($speakerItems.Count -eq 0){
            # Audio drivers can expose the playback row as a DataItem or custom
            # selectable element instead of a ListItem.
            $allPlaybackControls=$soundWindow.FindAll([System.Windows.Automation.TreeScope]::Descendants,[System.Windows.Automation.Condition]::TrueCondition)
            $speakerItems=@($allPlaybackControls|Where-Object{
                try{[string]$_.Current.Name -match '(?i)^\s*Speakers\b' -and [string]$_.Current.Name -notmatch '(?i)Headphones' -and $null -ne $_.GetCurrentPattern([System.Windows.Automation.SelectionItemPattern]::Pattern)}catch{$false}
            }|Sort-Object{[string]$_.Current.Name})
        }
        if($speakerItems.Count -eq 0){
            $baselineSpeakers=@($script:CurrentLiveDevices|Where-Object{[string]$_.Name -match '(?i)^\s*Speakers\b' -and [string]$_.Name -notmatch '(?i)Headphones'})
            if($baselineSpeakers.Count -gt 0){Write-Log '[Windows Sound] A speaker endpoint exists in the STAGE 06 baseline but is not accessible in the Playback window; no Default Format change was made.' 'ERROR';return $false}
            if($playbackTab.Count -eq 0){Write-Log '[Windows Sound] No accessible speaker endpoint was exposed on Playback; no endpoint format was changed.' 'WARN'}else{Write-Log '[Windows Sound] No speaker playback endpoint was detected; headphone endpoints are left untouched.' 'INFO'}
            return $true
        }
        Write-Log "[Windows Sound] Checking the Advanced > Default Format choice for $($speakerItems.Count) playback endpoint(s) named Speakers; headphone endpoints are excluded." 'STEP'
        foreach($speakerItem in $speakerItems){
            $speakerName=[string]$speakerItem.Current.Name
            $propertyWindow=$null
            try{
                $speakerItem.GetCurrentPattern([System.Windows.Automation.SelectionItemPattern]::Pattern).Select();Start-Sleep -Milliseconds 100
                $buttons=$soundWindow.FindAll([System.Windows.Automation.TreeScope]::Descendants,(New-Object System.Windows.Automation.PropertyCondition([System.Windows.Automation.AutomationElement]::ControlTypeProperty,[System.Windows.Automation.ControlType]::Button)))
                $propertiesButton=@($buttons|Where-Object{[string]$_.Current.Name -match '(?i)^Properties\s*\.{0,3}$'}|Select-Object -First 1)
                if($propertiesButton.Count -eq 0){throw "The Properties button was not exposed for '$speakerName'."}
                $propertiesButton[0].GetCurrentPattern([System.Windows.Automation.InvokePattern]::Pattern).Invoke()
                $deadline=(Get-Date).AddSeconds(10)
                do{$propertyWindows=@($root.FindAll([System.Windows.Automation.TreeScope]::Children,$trueCondition)|Where-Object{[string]$_.Current.Name -match '(?i)^Speakers\s+Properties$'});if($propertyWindows.Count -gt 0){$propertyWindow=$propertyWindows[0];break};Start-Sleep -Milliseconds 200}while((Get-Date) -lt $deadline)
                if(-not $propertyWindow){throw "The Properties dialog for '$speakerName' did not appear."}
                $propertyTabs=$propertyWindow.FindAll([System.Windows.Automation.TreeScope]::Descendants,$tabCondition)
                $advancedTab=@($propertyTabs|Where-Object{[string]$_.Current.Name -match '(?i)^Advanced$'}|Select-Object -First 1)
                if($advancedTab.Count -eq 0){throw "The Advanced tab is unavailable for '$speakerName'."}
                $advancedTab[0].GetCurrentPattern([System.Windows.Automation.SelectionItemPattern]::Pattern).Select();Start-Sleep -Milliseconds 150
                $textCondition=New-Object System.Windows.Automation.PropertyCondition([System.Windows.Automation.AutomationElement]::ControlTypeProperty,[System.Windows.Automation.ControlType]::Text)
                $texts=$propertyWindow.FindAll([System.Windows.Automation.TreeScope]::Descendants,$textCondition)
                $formatLabel=@($texts|Where-Object{[string]$_.Current.Name -match '(?i)^\s*Default Format\s*$'}|Select-Object -First 1)
                $comboCondition=New-Object System.Windows.Automation.PropertyCondition([System.Windows.Automation.AutomationElement]::ControlTypeProperty,[System.Windows.Automation.ControlType]::ComboBox)
                $formatCombos=$propertyWindow.FindAll([System.Windows.Automation.TreeScope]::Descendants,$comboCondition)
                $formatCombo=$null
                if($formatLabel.Count -gt 0 -and $formatCombos.Count -gt 0){$labelRect=$formatLabel[0].Current.BoundingRectangle;$ranked=@($formatCombos|ForEach-Object{$r=$_.Current.BoundingRectangle;[pscustomobject]@{Element=$_;Distance=([Math]::Abs([double]($r.Top-$labelRect.Top))*4)+[Math]::Abs([double]($r.Left-$labelRect.Right))}}|Sort-Object Distance);if($ranked.Count -gt 0 -and $ranked[0].Distance -lt 260){$formatCombo=$ranked[0].Element}}
                if(-not $formatCombo){throw "The Default Format dropdown is unavailable for '$speakerName'."}
                try{$formatCombo.GetCurrentPattern([System.Windows.Automation.ExpandCollapsePattern]::Pattern).Expand()}catch{$formatCombo.SetFocus();$shell=New-Object -ComObject WScript.Shell;try{$shell.SendKeys('%{DOWN}')}finally{[void][Runtime.InteropServices.Marshal]::ReleaseComObject($shell)}}
                Start-Sleep -Milliseconds 150
                $formatItems=$propertyWindow.FindAll([System.Windows.Automation.TreeScope]::Descendants,$listCondition)
                $rankedFormats=@()
                foreach($formatItem in $formatItems){$formatText=[string]$formatItem.Current.Name;if($formatText -match '(?i)(?<channels>\d+)\s*channel,\s*(?<bits>\d+)\s*bit,\s*(?<rate>\d+)\s*Hz'){$rankedFormats+=,[pscustomobject]@{Element=$formatItem;Name=$formatText;Bits=[int]$Matches.bits;Rate=[int]$Matches.rate}}}
                if($rankedFormats.Count -eq 0){$propertyProcessId=[int]$propertyWindow.Current.ProcessId;$rootFormatItems=$root.FindAll([System.Windows.Automation.TreeScope]::Descendants,$listCondition);foreach($formatItem in $rootFormatItems){if([int]$formatItem.Current.ProcessId -ne $propertyProcessId){continue};$formatText=[string]$formatItem.Current.Name;if($formatText -match '(?i)(?<channels>\d+)\s*channel,\s*(?<bits>\d+)\s*bit,\s*(?<rate>\d+)\s*Hz'){$rankedFormats+=,[pscustomobject]@{Element=$formatItem;Name=$formatText;Bits=[int]$Matches.bits;Rate=[int]$Matches.rate}}}}
                $bestFormat=$rankedFormats|Sort-Object @{Expression='Bits';Descending=$true},@{Expression='Rate';Descending=$true}|Select-Object -First 1
                if(-not $bestFormat){throw "Windows did not expose the supported Default Format choices for '$speakerName'."}
                $bestFormat.Element.GetCurrentPattern([System.Windows.Automation.SelectionItemPattern]::Pattern).Select();Start-Sleep -Milliseconds 120
                $reportedFormat=[string]$formatCombo.Current.Name
                if($reportedFormat -notmatch ('(?i)'+$bestFormat.Bits+'\s*bit') -or $reportedFormat -notmatch ('(?i)'+$bestFormat.Rate+'\s*Hz')){
                    $selected=@();try{$selected=$formatCombo.GetCurrentPattern([System.Windows.Automation.SelectionPattern]::Pattern).Current.GetSelection()}catch{}
                    if($selected.Count -gt 0){$reportedFormat=[string]$selected[0].Current.Name}
                }
                if($reportedFormat -notmatch ('(?i)'+$bestFormat.Bits+'\s*bit') -or $reportedFormat -notmatch ('(?i)'+$bestFormat.Rate+'\s*Hz')){throw "The Default Format selection was not confirmed (wanted $($bestFormat.Name); control reported '$reportedFormat')."}
                $propertyButtons=$propertyWindow.FindAll([System.Windows.Automation.TreeScope]::Descendants,(New-Object System.Windows.Automation.PropertyCondition([System.Windows.Automation.AutomationElement]::ControlTypeProperty,[System.Windows.Automation.ControlType]::Button)))
                $apply=@($propertyButtons|Where-Object{[string]$_.Current.Name -match '(?i)^Apply$' -and $_.Current.IsEnabled}|Select-Object -First 1);if($apply.Count -gt 0){try{$apply[0].GetCurrentPattern([System.Windows.Automation.InvokePattern]::Pattern).Invoke()}catch{}}
                $ok=@($propertyButtons|Where-Object{[string]$_.Current.Name -match '(?i)^OK$'}|Select-Object -First 1);if($ok.Count -gt 0){$ok[0].GetCurrentPattern([System.Windows.Automation.InvokePattern]::Pattern).Invoke()}
                Write-Log "[Windows Sound] '$speakerName' now uses its highest exposed Default Format: $($bestFormat.Name)." 'OK'
            }catch{
                $allOk=$false;Write-Log "[Windows Sound] Could not set the highest supported format for '$speakerName': $($_.Exception.Message)" 'ERROR'
                if($propertyWindow){try{$propertyWindow.GetCurrentPattern([System.Windows.Automation.WindowPattern]::Pattern).Close()}catch{}}
            }
        }
        return $allOk
    }catch{Write-Log "[Windows Sound] Playback format automation did not complete: $($_.Exception.Message)" 'ERROR';return $false}
    finally{if($ownedDialog -and $soundWindow){try{$soundWindow.GetCurrentPattern([System.Windows.Automation.WindowPattern]::Pattern).Close()}catch{}}}
}

function Set-PotPlayerRequestedVideoPreferences {
    if($script:UnattendedRestartViolation){Write-Log '[PotPlayer] Preference automation was blocked because an earlier installer reported a restart-suppression violation.' 'ERROR';return $false}
    try{Add-Type -AssemblyName UIAutomationClient -ErrorAction Stop;Add-Type -AssemblyName UIAutomationTypes -ErrorAction Stop}catch{Write-Log "[PotPlayer] Windows UI Automation is unavailable: $($_.Exception.Message)" 'ERROR';return $false}
    $process=@(Get-Process -Name 'PotPlayerMini64','PotPlayer64','PotPlayer' -ErrorAction SilentlyContinue|Where-Object{$_.MainWindowHandle -ne [IntPtr]::Zero}|Select-Object -First 1)
    $ownedProcess=$false
    if($process.Count -eq 0){
        $playerPath=''
        foreach($candidate in @((Join-Path ([Environment]::GetFolderPath([Environment+SpecialFolder]::ProgramFiles)) 'DAUM\PotPlayer\PotPlayerMini64.exe'),(Join-Path ([Environment]::GetFolderPath([Environment+SpecialFolder]::ProgramFilesX86)) 'DAUM\PotPlayer\PotPlayerMini64.exe'))){if($candidate -and (Test-Path -LiteralPath $candidate -PathType Leaf)){$playerPath=$candidate;break}}
        if($playerPath){try{$p=Start-Process -FilePath $playerPath -WindowStyle Normal -PassThru -ErrorAction Stop;$ownedProcess=$true}catch{Write-Log "[PotPlayer] Could not start the installed x64 player: $($_.Exception.Message)" 'ERROR';return $false}}
        else{
            $startApp=@(Get-StartApps -ErrorAction SilentlyContinue|Where-Object{[string]$_.Name -match '(?i)PotPlayer' -and [string]$_.AppID}|Select-Object -First 1)
            if($startApp.Count -gt 0){try{Start-Process -FilePath (Join-Path $env:SystemRoot 'explorer.exe') -ArgumentList ('shell:AppsFolder\'+[string]$startApp[0].AppID) -WindowStyle Normal -ErrorAction Stop|Out-Null;$ownedProcess=$true}catch{}}
            else{Write-Log '[PotPlayer] No installed x64 desktop player or Store app was found; screenshot preferences cannot be applied.' 'ERROR';return $false}
        }
    }
    $deadline=(Get-Date).AddSeconds(45);$playerProcess=$null
    do{
        $playerProcess=@(Get-Process -Name 'PotPlayerMini64','PotPlayer64','PotPlayer' -ErrorAction SilentlyContinue|Where-Object{$_.MainWindowHandle -ne [IntPtr]::Zero}|Select-Object -First 1)
        if($playerProcess.Count -gt 0){break}
        Start-Sleep -Milliseconds 250
    }while((Get-Date) -lt $deadline)
    if($playerProcess.Count -eq 0){Write-Log '[PotPlayer] The x64 player window did not become available for unattended preferences automation.' 'ERROR';return $false}
    $pidValue=[int]$playerProcess[0].Id;$shell=$null
    try{
        $shell=New-Object -ComObject WScript.Shell
        [void]$shell.AppActivate($pidValue)
        $topCondition=[System.Windows.Automation.Condition]::TrueCondition
        $preferences=$null
        $main=[System.Windows.Automation.AutomationElement]::FromHandle([IntPtr]$playerProcess[0].MainWindowHandle)
        if([string]$main.Current.Name -match '(?i)Preferences'){$preferences=$main}
        for($openAttempt=0;(-not $preferences) -and $openAttempt -lt 3;$openAttempt++){
            [void]$shell.AppActivate($pidValue)
            Start-Sleep -Milliseconds 250
            $shell.SendKeys('{F5}')
            $deadline=(Get-Date).AddSeconds(15)
            do{
                $tops=[System.Windows.Automation.AutomationElement]::RootElement.FindAll([System.Windows.Automation.TreeScope]::Children,$topCondition)
                foreach($top in $tops){try{if([int]$top.Current.ProcessId -eq $pidValue -and [string]$top.Current.Name -match '(?i)Preferences'){$preferences=$top;break}}catch{}}
                if($preferences){break}
                Start-Sleep -Milliseconds 250
            }while((Get-Date) -lt $deadline)
        }
        if(-not $preferences){Write-Log '[PotPlayer] Preferences did not open after restoring the player and retrying F5; no screenshot settings were changed.' 'ERROR';return $false}
        $preferences=Get-PotPlayerFreshPreferenceWindow -Window $preferences
        $controlsDeadline=(Get-Date).AddSeconds(8)
        $navCount=0;$tabCount=0;$descendantCount=0
        do{
            try{
                $treeCondition=New-Object System.Windows.Automation.PropertyCondition([System.Windows.Automation.AutomationElement]::ControlTypeProperty,[System.Windows.Automation.ControlType]::Tree)
                $tabCondition=New-Object System.Windows.Automation.PropertyCondition([System.Windows.Automation.AutomationElement]::ControlTypeProperty,[System.Windows.Automation.ControlType]::TabItem)
                $navCount=$preferences.FindAll([System.Windows.Automation.TreeScope]::Descendants,$treeCondition).Count
                $tabCount=$preferences.FindAll([System.Windows.Automation.TreeScope]::Descendants,$tabCondition).Count
                $descendantCount=$preferences.FindAll([System.Windows.Automation.TreeScope]::Descendants,[System.Windows.Automation.Condition]::TrueCondition).Count
                if($descendantCount -gt 0){break}
            }catch{}
            Start-Sleep -Milliseconds 300
            $preferences=Get-PotPlayerFreshPreferenceWindow -Window $preferences
        }while((Get-Date) -lt $controlsDeadline)
        if($descendantCount -le 0){Write-Log '[PotPlayer] Preferences opened but expose no accessible child controls. The requested page settings cannot be safely reported as applied.' 'ERROR';return $false}
        if($navCount -le 0 -or $tabCount -le 0){Write-Log "[PotPlayer] Owner-drawn navigation detected (UIA tree=$navCount, tabs=$tabCount, child controls=$descendantCount); using verified keyboard fallbacks." 'WARN'}
        Write-Log '[PotPlayer] Applying the screenshot-selected Video, Pixel Shaders, 3D Mode, Colorspaces, and Audio preferences through the player UI.' 'STEP'
        $allOk=$true
        if(-not (Select-PotPlayerPreferenceCategory -Window $preferences -Name 'Video')){$allOk=$false}
        if(-not (Set-PotPlayerUiTab -Window $preferences -Name 'Video')){$allOk=$false}
        $preferredGpu=Get-PotPlayerPreferredGraphicsName
        $videoCombos=@(
            [pscustomobject]@{Label='Video Renderer';Value='Built-in Direct3D 11 Video Renderer';Optional=$false},
            [pscustomobject]@{Label='VMR Surface';Value='3D Texture';Optional=$false},
            [pscustomobject]@{Label='Direct3D Render Device';Value=$preferredGpu;Optional=$true},
            [pscustomobject]@{Label='Direct3D Presentation';Value='Auto';Optional=$false},
            [pscustomobject]@{Label='Resizer';Value='D3D11 Video Processor';Optional=$false},
            [pscustomobject]@{Label='Buffers';Value='7';Optional=$false},
            [pscustomobject]@{Label='Surface Format';Value='32-bit floating point';Optional=$false},
            [pscustomobject]@{Label='Fullscreen exclusive mode';Value='Disable';Optional=$false},
            [pscustomobject]@{Label='Color key';Value='Auto';Optional=$true}
        )
        foreach($setting in $videoCombos){if($setting.Value -and -not (Set-PotPlayerUiCombo -Window $preferences -Label $setting.Label -Value $setting.Value -Optional:([bool]$setting.Optional))){$allOk=$false}}
        foreach($setting in @(
            @('10-bit output','On',$false),@('Restrict mouse cursor to current display','On',$true),@('Enable VMR Mixing Mode','Off',$false),@('Use a new vsync method','On',$true),@('Use limited (16-235) color range','Off',$false),@("Don't wait for vertical sync",'On',$false),@('D3D11 GPU Super Resolution','On',$true),@('Use Vsync time calculate','Off',$true),@('Enable flip mode compatibility','On',$true),@('D3D11 GPU RTX Video HDR','On',$true),@('Use H/W HDR output mode','On',$true),@('Disable 3D subtitle depth correction','Indeterminate',$true),@('Use exclusive screen mode (fixes problems when using DXVA on 2nd display)','Off',$true)
        )){if(-not (Set-PotPlayerUiCheckbox -Window $preferences -Name $setting[0] -DesiredState $setting[1] -Optional:([bool]$setting[2]))){$allOk=$false}}

        if(-not (Set-PotPlayerUiTab -Window $preferences -Name 'Pixel Shaders')){$allOk=$false}
        foreach($setting in @(
            @('Enable Display ICC Color Gamut Correction','On',$false),@('Enable YCgCo Colorspace Correction','On',$false),@('Enable SMPTE ST 2084 HDR Correction','On',$false),@('HDR10+ dynamic tone mapping','On',$false),@('Enable SMPTE ST 2086 HDR Correction','On',$false)
        )){if(-not (Set-PotPlayerUiCheckbox -Window $preferences -Name $setting[0] -DesiredState $setting[1] -Optional:([bool]$setting[2]))){$allOk=$false}}
        if(-not (Set-PotPlayerUiRangeValue -Window $preferences -Label 'SDR monitor luminance(170 nits)' -Value 170 -Optional)){$allOk=$false}
        $preferences=Get-PotPlayerFreshPreferenceWindow -Window $preferences
        $enableChecks=$preferences.FindAll([System.Windows.Automation.TreeScope]::Descendants,(New-Object System.Windows.Automation.PropertyCondition([System.Windows.Automation.AutomationElement]::ControlTypeProperty,[System.Windows.Automation.ControlType]::CheckBox)))
        foreach($enableCheck in @($enableChecks|Where-Object{[string]$_.Current.Name -match '(?i)^Enable$'})){try{$toggle=$enableCheck.GetCurrentPattern([System.Windows.Automation.TogglePattern]::Pattern);if($toggle.Current.ToggleState -ne [System.Windows.Automation.ToggleState]::On -and $enableCheck.Current.IsEnabled){$toggle.Toggle()};if($toggle.Current.ToggleState -ne [System.Windows.Automation.ToggleState]::On){$allOk=$false}}catch{$allOk=$false}}

        if(-not (Set-PotPlayerUiTab -Window $preferences -Name '3D Mode')){$allOk=$false}
        foreach($setting in @(
            [pscustomobject]@{Label='Output Mode';Value='Individual View: SBS (Side by Side)';Optional=$false},
            [pscustomobject]@{Label='3D Video Mode';Value='Enable 3D Video Mode';Optional=$false},
            [pscustomobject]@{Label='Input (Source)';Value='SBS (Side by Side)';Optional=$false},
            [pscustomobject]@{Label='Output (Screen)';Value='NVIDIA 3D Vision';Optional=$true}
        )){if(-not (Set-PotPlayerUiCombo -Window $preferences -Label $setting.Label -Value $setting.Value -Optional:([bool]$setting.Optional))){$allOk=$false}}
        foreach($setting in @(@('Enable H.264 MVC 3D Decoder','On',$true),@('Full resolution','On',$false),@('Swap left/right images','Off',$false),@('Auto detect 3D input format (based on filename suffixes eg. -lr,-ab)','On',$false))){if(-not (Set-PotPlayerUiCheckbox -Window $preferences -Name $setting[0] -DesiredState $setting[1] -Optional:([bool]$setting[2]))){$allOk=$false}}

        if(-not (Set-PotPlayerUiTab -Window $preferences -Name 'Colorspaces')){$allOk=$false}
        foreach($setting in @(
            [pscustomobject]@{Label='Output color space';Value='Auto';Optional=$false},
            [pscustomobject]@{Label='Direct conversion';Value='Auto';Optional=$false},
            [pscustomobject]@{Label='YCbCr <-> RGB conv.';Value='Auto';Optional=$false},
            [pscustomobject]@{Label='YCbCr processing area';Value='Full (Y: 0-255, CbCr: 1-255)';Optional=$false},
            [pscustomobject]@{Label='RGB processing area';Value='Full (RGB: 0-255, PC standard)';Optional=$false}
        )){if(-not (Set-PotPlayerUiCombo -Window $preferences -Label $setting.Label -Value $setting.Value -Optional:([bool]$setting.Optional))){$allOk=$false}}
        foreach($setting in @(@('Multi-threaded conversion','On',$false),@('High quality YUY2/RGB24/32 conversion','On',$false),@('Use hardware color controls (if possible)','On',$false))){if(-not (Set-PotPlayerUiCheckbox -Window $preferences -Name $setting[0] -DesiredState $setting[1] -Optional:([bool]$setting[2]))){$allOk=$false}}
        foreach($setting in @('Brightness','Contrast','Saturation','Hue')){if(-not (Set-PotPlayerUiRangeValue -Window $preferences -Label $setting -Value 50)){$allOk=$false}}

        if(-not (Select-PotPlayerPreferenceCategory -Window $preferences -Name 'Audio')){$allOk=$false}
        if(-not (Set-PotPlayerUiTab -Window $preferences -Name 'Audio')){$allOk=$false}
        foreach($setting in @(
            [pscustomobject]@{Label='Audio Renderer';Value='Built-in WASAPI Audio Renderer';Optional=$false;Offset=0},
            [pscustomobject]@{Label='Pass-through Renderer';Value='Default output device';Optional=$false;Offset=0},
            [pscustomobject]@{Label='2nd Audio Renderer';Value='Do not use';Optional=$false;Offset=0},
            [pscustomobject]@{Label='Speakers';Value='2/0/0+LFE - 2.1 Stereo';Optional=$false;Offset=0},
            [pscustomobject]@{Label='Speakers';Value='32-bit (floating point)';Optional=$false;Offset=1},
            [pscustomobject]@{Label='Sample rate';Value='192000Hz';Optional=$false;Offset=0},
            [pscustomobject]@{Label='Sample rate';Value='High quality';Optional=$false;Offset=1},
            [pscustomobject]@{Label='Resample';Value='When sample rate is larger';Optional=$false;Offset=0},
            [pscustomobject]@{Label='Output';Value='LPCM';Optional=$false;Offset=0}
        )){if(-not (Set-PotPlayerUiCombo -Window $preferences -Label $setting.Label -Value $setting.Value -LabelComboOffset $setting.Offset -Optional:([bool]$setting.Optional))){$allOk=$false}}
        foreach($setting in @(
            @('Use pass-through output when at*','Off',$true),@('Normalize matrix','Off',$false),@('Expand stereo to center','On',$false),@('Expand stereo to surround','On',$false),@('Enable','Off',$false),@('Remove low frequencies','Off',$true)
        )){if(-not (Set-PotPlayerUiCheckbox -Window $preferences -Name $setting[0] -DesiredState $setting[1] -Optional:([bool]$setting[2]))){$allOk=$false}}
        foreach($setting in @('Front (100)','Center (100)','Surround (100)','LFE (100)')){if(-not (Set-PotPlayerUiRangeValue -Window $preferences -Label $setting -Value 100)){$allOk=$false}}

        $preferences=Get-PotPlayerFreshPreferenceWindow -Window $preferences
        $preferencesButtonCondition=New-Object System.Windows.Automation.PropertyCondition([System.Windows.Automation.AutomationElement]::ControlTypeProperty,[System.Windows.Automation.ControlType]::Button)
        $preferencesButtons=$preferences.FindAll([System.Windows.Automation.TreeScope]::Descendants,$preferencesButtonCondition)
        $applyButton=@($preferencesButtons|Where-Object{[string]$_.Current.Name -match '(?i)^Apply$'}|Select-Object -First 1)
        if($applyButton.Count -gt 0){try{$applyButton[0].GetCurrentPattern([System.Windows.Automation.InvokePattern]::Pattern).Invoke()}catch{}}
        $okButton=@($preferencesButtons|Where-Object{[string]$_.Current.Name -match '(?i)^OK$'}|Select-Object -First 1)
        if($okButton.Count -gt 0){try{$okButton[0].GetCurrentPattern([System.Windows.Automation.InvokePattern]::Pattern).Invoke()}catch{try{$shell.SendKeys('{ENTER}')}catch{}}}else{try{$shell.SendKeys('{ENTER}')}catch{}}
        if($allOk){
            Start-Sleep -Milliseconds 500
            [void]$shell.AppActivate($pidValue);$shell.SendKeys('{F5}')
            $verifyWindow=$null;$verifyDeadline=(Get-Date).AddSeconds(15)
            do{
                try{$tops=[System.Windows.Automation.AutomationElement]::RootElement.FindAll([System.Windows.Automation.TreeScope]::Children,$topCondition);foreach($top in $tops){if([int]$top.Current.ProcessId -eq $pidValue -and [string]$top.Current.Name -match '(?i)Preferences'){$verifyWindow=$top;break}}}catch{}
                if($verifyWindow){break};Start-Sleep -Milliseconds 250
            }while((Get-Date) -lt $verifyDeadline)
            if(-not $verifyWindow){$allOk=$false;Write-Log '[PotPlayer] Preferences could not be reopened for the required saved-state check.' 'ERROR'}
            else{
                if((Select-PotPlayerPreferenceCategory -Window $verifyWindow -Name 'Video') -and (Set-PotPlayerUiTab -Window $verifyWindow -Name 'Pixel Shaders')){
                    $hdr10PlusState=Get-PotPlayerUiCheckboxState -Window $verifyWindow -Name 'HDR10+ dynamic tone mapping'
                    if($hdr10PlusState -eq 'On'){Write-Log '[PotPlayer] Saved-state check confirms HDR10+ dynamic tone mapping is enabled.' 'OK'}
                    else{$allOk=$false;Write-Log "[PotPlayer] Saved-state check did not confirm HDR10+ dynamic tone mapping enabled (state='$hdr10PlusState')." 'ERROR'}
                }else{$allOk=$false;Write-Log '[PotPlayer] Saved-state check could not navigate back to Video > Pixel Shaders.' 'ERROR'}
                try{$shell.SendKeys('{ESC}')}catch{}
            }
        }
        if($allOk){Write-Log "[PotPlayer] Requested Video, Pixel Shaders, 3D Mode, Colorspaces, and Audio options were applied and the HDR10+ setting persisted for the detected graphics device '$preferredGpu'." 'OK';return $true}
        Write-Log '[PotPlayer] Some requested settings were not exposed or could not be confirmed. Supported controls were applied; review the per-setting messages above.' 'ERROR'
        return $false
    }catch{Write-Log "[PotPlayer] Preference application did not complete: $($_.Exception.Message)" 'ERROR';return $false}
    finally{if($shell){try{[void][Runtime.InteropServices.Marshal]::ReleaseComObject($shell)}catch{}};if($ownedProcess -and $playerProcess.Count -gt 0){Write-Log '[PotPlayer] The unattended settings pass started the player; it remains open with the applied preferences.' 'INFO'}}
}

function Invoke-UniversalMediaPlaybackPackageStage {
    param([object[]]$InstalledSoftware=@())
    if($script:UPnPDevicesInstall){Write-Log '[Media packages] Codec, player, renderer, speaker-format and PotPlayer settings work is excluded by -uPNPDevicesInstall.' 'INFO';return $true}
    if($script:UnattendedRestartViolation){Write-Log '[Media packages] Stage blocked because an earlier installer reported a restart-suppression violation.' 'ERROR';return $false}
    $packageRoot=Join-Path $DownloadRoot '05 Universal Media Playback and Codecs'
    $storeRoot=Join-Path $packageRoot 'Microsoft Store Packages'
    $winget=Get-Command winget.exe -ErrorAction SilentlyContinue
    $wingetPath=if($winget){[string]$winget.Source}else{''}
    $storeApps=@(
        [pscustomobject]@{Name='GIMP Image Editor (Microsoft Store)';Id='9PNSJCLXDZ0V';Pattern='(?i)GIMP|9PNSJCLXDZ0V';Folder='GIMP Image Editor'},
        [pscustomobject]@{Name='Firefox Browser (Microsoft Store)';Id='9NZVDKPMR9RD';Pattern='(?i)Firefox|9NZVDKPMR9RD';Folder='Firefox Browser'},
        [pscustomobject]@{Name='PotPlayer (Microsoft Store)';Id='XP8BSBGQW2DKS0';Pattern='(?i)PotPlayer|XP8BSBGQW2DKS0';Folder='PotPlayer'},
        [pscustomobject]@{Name='Microsoft Web Media Extensions';Id='9N5TDP8VCMHS';Pattern='(?i)Web.?Media.?Extensions|9N5TDP8VCMHS';Folder='Web Media Extensions'}
    )
    if($script:DownloadAllContentMode){
        Write-Log 'STAGE 07A - Archiving universal media playback and codec packages before any installation.' 'STEP'
        [void](Initialize-MicrosoftStoreForCurrentUser)
        if($wingetPath){
            $sourceOut=Join-Path $env:TEMP ("Phreak-MsStore-SourceUpdate-{0}.out" -f [guid]::NewGuid().ToString('N'))
            $sourceErr=Join-Path $env:TEMP ("Phreak-MsStore-SourceUpdate-{0}.err" -f [guid]::NewGuid().ToString('N'))
            $sourceProcess=$null
            try{
                Write-Log '[Microsoft Store] Refreshing the online WinGet msstore source after applying Store-compatible Windows Update policy.' 'STEP'
                $sourceProcess=Start-Process -FilePath $wingetPath -ArgumentList @('source','update','--name','msstore','--disable-interactivity') -PassThru -NoNewWindow -RedirectStandardOutput $sourceOut -RedirectStandardError $sourceErr -ErrorAction Stop
                if(-not $sourceProcess.WaitForExit(120000)){
                    Write-Log '[Microsoft Store] Online source refresh exceeded two minutes; stopping this refresh and continuing to per-app cache attempts.' 'WARN'
                    try{& taskkill.exe /PID $sourceProcess.Id /T /F 2>&1|Out-Null}catch{try{$sourceProcess.Kill($true)}catch{}}
                }else{
                    try{$sourceProcess.WaitForExit()}catch{}
                    if([int]$sourceProcess.ExitCode -eq 0){Write-Log '[Microsoft Store] WinGet msstore source refresh completed.' 'OK'}
                    else{$sourceDetails='';try{if(Test-Path -LiteralPath $sourceErr){$sourceDetails=(Get-Content -LiteralPath $sourceErr -Raw -ErrorAction SilentlyContinue).Trim()}}catch{};Write-Log "[Microsoft Store] WinGet source refresh returned $($sourceProcess.ExitCode); per-app cache attempts will continue. $sourceDetails" 'WARN'}
                }
            }catch{Write-Log "[Microsoft Store] WinGet source refresh could not run; per-app cache attempts will continue. $($_.Exception.Message)" 'WARN'}
        }else{Write-Log '[Microsoft Store] WinGet is unavailable; online Store package caching cannot run in this session.' 'WARN'}
        foreach($app in $storeApps){
            $cache=Join-Path $storeRoot $app.Folder
            if(-not $wingetPath){Write-Log "[$($app.Name)] WinGet is unavailable, so its optional Store payload could not be cached." 'WARN';continue}
            if(Test-InstalledStorePackageByName -NamePattern $app.Pattern){Write-Log "[$($app.Name)] Already installed; the current Store payload will still be staged for the offline archive." 'INFO'}
            try{[void](Save-StorePackageToOfflineCache -WingetPath $wingetPath -PackageId $app.Id -CacheDirectory $cache -Label $app.Name -NamePattern $app.Pattern)}
            catch{Write-Log "[$($app.Name)] Store payload cache attempt failed: $($_.Exception.Message)" 'WARN'}
        }
        $lavDirectory=Join-Path $packageRoot 'LAV Filters Free-Codecs Current'
        $lavPath=Join-Path $lavDirectory 'LAVFilters-Free-Codecs-current.exe'
        $lavManifestPath=Join-Path $lavDirectory 'LAV-Filters-FreeCodecs-Current.json'
        $lavCacheText='LAV Filters core installer'
        $lavCacheRecord=Get-OneTimeAppCacheRecord -Text $lavCacheText
        $lavSource=$null
        if($lavCacheRecord -and [bool]$lavCacheRecord.Downloaded){
            if(Test-OneTimeAppCacheArtifact -Record $lavCacheRecord){
                $lavPath=[string]$lavCacheRecord.FilePath
                $lavSource=[pscustomobject]@{Version=[string]$lavCacheRecord.Version;Uri=[string]$lavCacheRecord.SourceUri;PageUrl='https://www.free-codecs.com/lav_filters_download.htm'}
                Write-Log "[LAV Filters] Reusing the first verified core installer from the universal Desktop AppCache at '$lavPath'; the Free-Codecs listing will not be queried and no library will be downloaded again." 'OK'
            }else{
                $script:OneTimeAppCacheBlockingFailure=$true
                Register-GlobalDownloadResult -Uri ([string]$lavCacheRecord.SourceUri) -Destination ([string]$lavCacheRecord.FilePath) -Label 'LAV Filters core installer (pinned AppCache)' -Succeeded $false -ExpectedSHA256 ([string]$lavCacheRecord.FileSHA256) -ErrorMessage 'The first pinned LAV installer is missing or changed; replacement downloads are blocked.'
                Write-Log '[LAV Filters] The first pinned AppCache installer is missing or changed; no replacement request will be made.' 'ERROR'
            }
        }elseif($script:OneTimeAppCacheReadError){
            $script:OneTimeAppCacheBlockingFailure=$true
            Write-Log '[LAV Filters] AppCache state is unreadable; the core installer lookup is blocked to prevent a second download.' 'ERROR'
        }elseif(Test-Path -LiteralPath $lavPath -PathType Leaf){
            $manifest=$null
            if(Test-Path -LiteralPath $lavManifestPath -PathType Leaf){try{$manifest=Get-Content -LiteralPath $lavManifestPath -Raw -ErrorAction Stop|ConvertFrom-Json -ErrorAction Stop}catch{Write-Log "[LAV Filters] Existing offline manifest could not be read; the local installer will remain pinned. $($_.Exception.Message)" 'WARN'}}
            $localVersion=if($manifest -and [string]$manifest.Version){[string]$manifest.Version}else{''}
            if(-not $localVersion){try{$localInfo=[Diagnostics.FileVersionInfo]::GetVersionInfo($lavPath);$localVersion=[string]$localInfo.ProductVersion;if(-not $localVersion){$localVersion=[string]$localInfo.FileVersion}}catch{}}
            if(-not $localVersion){$localVersion='offline-cached'}
            $localUri=if($manifest -and [string]$manifest.Uri){[string]$manifest.Uri}else{'https://www.free-codecs.com/lav_filters_download.htm'}
            $lavSource=[pscustomobject]@{Version=$localVersion;Uri=$localUri;PageUrl='https://www.free-codecs.com/lav_filters_download.htm'}
            [void](Set-OneTimeAppCacheState -Text $lavCacheText -Path $lavPath -Uri $localUri -Version $localVersion -Downloaded)
            Register-GlobalDownloadResult -Uri $localUri -Destination $lavPath -Label "LAV Filters $localVersion (existing Desktop offline copy)" -Succeeded $true
            Write-Log "[LAV Filters] Found the offline installer at '$lavPath'; it has been pinned in AppCache and will not be re-downloaded." 'OK'
        }else{
            $lavSource=Get-FreeCodecsDownloadSource -PageUrl 'https://www.free-codecs.com/lav_filters_download.htm' -ProductName 'LAV Filters' -FileNamePattern 'LAVFilters-(?<version>\d+\.\d+\.\d+-\d+)\.exe'
            if(-not $lavSource){
                Write-Log '[LAV Filters] No current nightly installer was resolved from Free-Codecs; trying its current stable installer listing.' 'WARN'
                $lavSource=Get-FreeCodecsDownloadSource -PageUrl 'https://www.free-codecs.com/lav_filters_download.htm' -ProductName 'LAV Filters' -FileNamePattern 'LAVFilters-(?<version>\d+\.\d+)-Installer\.exe'
            }
        }
        if($lavSource){
            try{[pscustomobject]@{Version=[string]$lavSource.Version;Uri=[string]$lavSource.Uri;PageUrl=[string]$lavSource.PageUrl;Resolved=(Get-Date).ToString('o')}|ConvertTo-Json -Depth 4|Set-Content -LiteralPath $lavManifestPath -Encoding UTF8 -ErrorAction Stop}catch{Write-Log "[LAV Filters] Could not persist current Free-Codecs version metadata: $($_.Exception.Message). The pinned installer file remains usable." 'WARN'}
            [void](Invoke-OfficialDownloadAndInstall -Label ("LAV Filters core installer from current Free-Codecs listing v{0}" -f $lavSource.Version) -Uri $lavSource.Uri -Destination $lavPath -Arguments '/SP- /VERYSILENT /SUPPRESSMSGBOXES /NORESTART')
        }elseif(-not $script:OneTimeAppCacheBlockingFailure){
            Register-GlobalDownloadResult -Uri 'https://www.free-codecs.com/lav_filters_download.htm' -Destination $lavPath -Label 'LAV Filters current x64 installer from Free-Codecs' -Succeeded $false -ErrorMessage 'Neither the current Free-Codecs nightly installer nor its current stable installer could be resolved.'
        }
        $lavMvcDirectory=Join-Path $packageRoot 'LAV Filters MVC Offline Add-on'
        [void](Invoke-OfficialDownloadAndInstall -Label 'LAV Filters H.264 MVC 3D Decoder x86 v0.83' -Uri 'https://files.1f0.de/lavf/plugins/libmfxsw32-v3.7z' -Destination (Join-Path $lavMvcDirectory 'libmfxsw32-v3.7z'))
        if([Environment]::Is64BitOperatingSystem){[void](Invoke-OfficialDownloadAndInstall -Label 'LAV Filters H.264 MVC 3D Decoder x64 v0.83' -Uri 'https://files.1f0.de/lavf/plugins/libmfxsw64-v3.7z' -Destination (Join-Path $lavMvcDirectory 'libmfxsw64-v3.7z'))}
        [void](Invoke-OfficialDownloadAndInstall -Label '7-Zip portable extractor 26.06' -Uri 'https://github.com/ip7z/7zip/releases/download/26.06/7zr.exe' -Destination (Join-Path $lavMvcDirectory '7zr-26.06.exe'))
        $madVrDirectory=Join-Path $packageRoot 'madVR'
        New-Item -ItemType Directory -Force -Path $madVrDirectory -ErrorAction Stop|Out-Null
        $madVrSetupPath=Join-Path $madVrDirectory 'madvr_Setup-Free-Codecs-current.exe'
        $madVrManifestPath=Join-Path $madVrDirectory 'madVR-FreeCodecs-Current.json'
        $madVrCacheRecord=Get-OneTimeAppCacheRecord -Text 'madVR installer'
        $madVrSource=$null
        if($madVrCacheRecord -and [bool]$madVrCacheRecord.Downloaded){
            if(Test-OneTimeAppCacheArtifact -Record $madVrCacheRecord){
                $madVrSetupPath=[string]$madVrCacheRecord.FilePath
                $cachedType=Get-MadVRPayloadType -Path $madVrSetupPath
                if($cachedType){
                    $madVrSource=[pscustomobject]@{Version=[string]$madVrCacheRecord.Version;Uri=[string]$madVrCacheRecord.SourceUri;PageUrl='https://www.free-codecs.com/madvr_download.htm'}
                    Register-GlobalDownloadResult -Uri ([string]$madVrCacheRecord.SourceUri) -Destination $madVrSetupPath -Label 'madVR installer/archive (pinned AppCache)' -Succeeded $true -ExpectedSHA256 ([string]$madVrCacheRecord.FileSHA256)
                    Write-Log "[madVR] Reusing its first verified offline $cachedType payload at '$madVrSetupPath'; no current listing lookup or new download." 'OK'
                }else{
                    $script:OneTimeAppCacheBlockingFailure=$true
                    Register-GlobalDownloadResult -Uri ([string]$madVrCacheRecord.SourceUri) -Destination $madVrSetupPath -Label 'madVR installer/archive (pinned AppCache)' -Succeeded $false -ExpectedSHA256 ([string]$madVrCacheRecord.FileSHA256) -ErrorMessage 'The pinned file is hash-valid but is neither a valid Windows installer nor a madVR renderer archive.'
                    Write-Log '[madVR] The pinned offline file does not contain a recognized installer or renderer archive; no replacement download will be requested.' 'ERROR'
                }
            }
            else{$script:OneTimeAppCacheBlockingFailure=$true;Register-GlobalDownloadResult -Uri ([string]$madVrCacheRecord.SourceUri) -Destination ([string]$madVrCacheRecord.FilePath) -Label 'madVR installer (pinned AppCache)' -Succeeded $false -ExpectedSHA256 ([string]$madVrCacheRecord.FileSHA256) -ErrorMessage 'The first pinned madVR setup is missing or changed; replacement downloads are blocked.';Write-Log '[madVR] The first pinned AppCache setup is missing or changed; no replacement request will be made.' 'ERROR'}
        }elseif($script:OneTimeAppCacheReadError){$script:OneTimeAppCacheBlockingFailure=$true;Write-Log '[madVR] AppCache state is unreadable; the setup lookup is blocked to prevent a second download.' 'ERROR'}
        elseif(Test-Path -LiteralPath $madVrSetupPath -PathType Leaf){
            $cachedManifest=$null
            if(Test-Path -LiteralPath $madVrManifestPath -PathType Leaf){try{$cachedManifest=Get-Content -LiteralPath $madVrManifestPath -Raw -ErrorAction Stop|ConvertFrom-Json -ErrorAction Stop}catch{Write-Log "[madVR] Existing offline manifest could not be read; the local setup will remain pinned. $($_.Exception.Message)" 'WARN'}}
            $cachedVersion=if($cachedManifest -and [string]$cachedManifest.Version){[string]$cachedManifest.Version}else{'offline-cached'}
            $cachedUri=if($cachedManifest -and [string]$cachedManifest.Uri){[string]$cachedManifest.Uri}else{'https://www.free-codecs.com/madvr_download.htm'}
            $cachedType=Get-MadVRPayloadType -Path $madVrSetupPath
            if($cachedType){
                $madVrSource=[pscustomobject]@{Version=$cachedVersion;Uri=$cachedUri;PageUrl='https://www.free-codecs.com/madvr_download.htm'}
                [void](Set-OneTimeAppCacheState -Text 'madVR installer' -Path $madVrSetupPath -Uri $cachedUri -Version $cachedVersion -Downloaded)
                Register-GlobalDownloadResult -Uri $cachedUri -Destination $madVrSetupPath -Label 'madVR setup/archive (existing Desktop offline copy)' -Succeeded $true
                Write-Log "[madVR] Found a valid $cachedType payload in the Desktop offline folder at '$madVrSetupPath'; no new download will be requested." 'OK'
            }else{
                Register-GlobalDownloadResult -Uri $cachedUri -Destination $madVrSetupPath -Label 'madVR setup/archive (existing Desktop offline copy)' -Succeeded $false -ErrorMessage 'The existing local file is neither a PE installer nor a madVR renderer archive.'
                Write-Log '[madVR] The existing offline file is not a recognized installer or renderer archive; it was not launched.' 'ERROR'
            }
        }else{
            $madVrSource=Get-FreeCodecsDownloadSource -PageUrl 'https://www.free-codecs.com/madvr_download.htm' -ProductName 'madVR' -FileNamePattern 'madvr_Setup\.exe'
        }
        if($madVrSource){
            try{[pscustomobject]@{Version=[string]$madVrSource.Version;Uri=[string]$madVrSource.Uri;PageUrl=[string]$madVrSource.PageUrl;Resolved=(Get-Date).ToString('o')}|ConvertTo-Json -Depth 4|Set-Content -LiteralPath $madVrManifestPath -Encoding UTF8 -ErrorAction Stop}catch{Write-Log "[madVR] Could not persist current Free-Codecs installer metadata: $($_.Exception.Message). The pinned setup remains usable." 'WARN'}
            $downloadLabel="madVR $($madVrSource.Version) current installer/archive from Free-Codecs"
            $downloadResult=Invoke-OfficialDownloadAndInstall -Label $downloadLabel -Uri $madVrSource.Uri -Destination $madVrSetupPath
            if($downloadResult.Downloaded){
                $madVrSetupPath=[string]$downloadResult.Path
                $downloadedType=Get-MadVRPayloadType -Path $madVrSetupPath
                if(-not $downloadedType){Register-GlobalDownloadResult -Uri $madVrSource.Uri -Destination $madVrSetupPath -Label $downloadLabel -Succeeded $false -ErrorMessage 'Free-Codecs returned neither a valid PE setup executable nor a renderer ZIP containing the x86/x64 filters.';Write-Log "[madVR] Downloaded payload failed format/content validation and will not be launched: '$madVrSetupPath'." 'ERROR'}
                else{
                    try{[pscustomobject]@{Version=[string]$madVrSource.Version;Uri=[string]$madVrSource.Uri;PageUrl=[string]$madVrSource.PageUrl;ArtifactKind=$downloadedType;Resolved=(Get-Date).ToString('o')}|ConvertTo-Json -Depth 4|Set-Content -LiteralPath $madVrManifestPath -Encoding UTF8 -ErrorAction Stop}catch{Write-Log "[madVR] Could not update the package-kind manifest. The verified offline payload remains usable. $($_.Exception.Message)" 'WARN'}
                    Write-Log "[madVR] Free-Codecs payload validated as a $downloadedType. It remains in the offline Desktop collection for the install stage." 'OK'
                }
            }
        }elseif(-not $script:OneTimeAppCacheBlockingFailure){
            Register-GlobalDownloadResult -Uri 'https://www.free-codecs.com/madvr_download.htm' -Destination $madVrSetupPath -Label 'madVR latest installer from Free-Codecs' -Succeeded $false -ErrorMessage 'The current Free-Codecs madVR setup link could not be resolved.'
        }
        $mpcVrDirectory=Join-Path $packageRoot 'MPC Video Renderer'
        $mpcVrArchive=Join-Path $mpcVrDirectory 'MPCVR-Free-Codecs-current.zip'
        $mpcVrSource=Get-FreeCodecsDownloadSource -PageUrl 'https://www.free-codecs.com/mpc_video_renderer_download.htm' -ProductName 'MPC Video Renderer' -FileNamePattern 'MpcVideoRenderer-[^"''<>\s]*\.zip'
        if($mpcVrSource){[void](Invoke-OfficialDownloadAndInstall -Label ("MPC Video Renderer {0} x64 archive from Free-Codecs" -f $mpcVrSource.Version) -Uri $mpcVrSource.Uri -Destination $mpcVrArchive)}
        else{Register-GlobalDownloadResult -Uri 'https://www.free-codecs.com/mpc_video_renderer_download.htm' -Destination $mpcVrArchive -Label 'MPC Video Renderer latest archive from Free-Codecs' -Succeeded $false -ErrorMessage 'The current Free-Codecs MPCVR ZIP link could not be resolved.'}
        $openCodecDirectory=Join-Path $packageRoot 'OpenCodec 64-bit'
        $openCodecPath=Join-Path $openCodecDirectory 'OpenCodecSetup64-Free-Codecs-current.exe'
        $openCodecSource=Get-FreeCodecsDownloadSource -PageUrl 'https://www.free-codecs.com/opencodec-for-potplayer_download.htm' -ProductName 'OpenCodec' -FileNamePattern 'OpenCodecSetup64\.exe'
        if($openCodecSource){[void](Invoke-OfficialDownloadAndInstall -Label ("OpenCodec x64 {0} from Free-Codecs (Core, OpenCodec, FFmpeg and Intel MVC components)" -f $openCodecSource.Version) -Uri $openCodecSource.Uri -Destination $openCodecPath)}
        else{Register-GlobalDownloadResult -Uri 'https://www.free-codecs.com/opencodec-for-potplayer_download.htm' -Destination $openCodecPath -Label 'OpenCodec x64 latest from Free-Codecs' -Succeeded $false -ErrorMessage 'The current Free-Codecs OpenCodec x64 link could not be resolved.'}
        if($wingetPath){
            $ffmpegDirectory=Join-Path $packageRoot 'FFmpeg WinGet Package'
            New-Item -ItemType Directory -Force -Path $ffmpegDirectory|Out-Null
            $ffmpegVersion=Get-WinGetLatestPackageVersion -WingetPath $wingetPath -PackageId 'Gyan.FFmpeg'
            [void](Invoke-OfflineAwareWinGetDownload -WingetPath $wingetPath -PackageId 'Gyan.FFmpeg' -CacheDirectory $ffmpegDirectory -Label 'FFmpeg (Gyan.FFmpeg)' -ExpectedVersion $ffmpegVersion)
        }else{
            $missing=Join-Path (Join-Path $packageRoot 'FFmpeg WinGet Package') 'FFmpeg-package-unavailable.zip'
            Register-GlobalDownloadResult -Uri 'winget:Gyan.FFmpeg' -Destination $missing -Label 'FFmpeg (Gyan.FFmpeg)' -Succeeded $false -ErrorMessage 'WinGet/App Installer was unavailable during the required global download phase.'
            Write-Log '[FFmpeg] WinGet is unavailable. The required FFmpeg package cannot be placed in the offline archive; the global download gate will stop before installation.' 'ERROR'
        }
        return $true
    }

    Write-Log 'STAGE 07G - Installing archived universal media players, codecs and FFmpeg in serial order.' 'STEP'
    $script:MediaPlaybackStageFailed=$false
    $script:LavFiltersStageFailed=$false
    $potPlayerInstalled=$false
    foreach($app in $storeApps){
        $cache=Join-Path $storeRoot $app.Folder
        $installed=Install-UniversalMediaStoreApp -App $app -CacheDirectory $cache -WingetPath $wingetPath
        if($app.Name -eq 'PotPlayer (Microsoft Store)' -and $installed){$potPlayerInstalled=$true}
    }
    if($potPlayerInstalled -or (Test-InstalledStorePackageByName -NamePattern $storeApps[0].Pattern)){[void](Set-PotPlayerDesktopShortcut)}

    $lavPath=Join-Path (Join-Path $packageRoot 'LAV Filters Free-Codecs Current') 'LAVFilters-Free-Codecs-current.exe'
    $lavCacheRecord=Get-OneTimeAppCacheRecord -Text 'LAV Filters core installer'
    if($lavCacheRecord -and [bool]$lavCacheRecord.Downloaded -and (Test-OneTimeAppCacheArtifact -Record $lavCacheRecord)){$lavPath=[string]$lavCacheRecord.FilePath}
    $lavMvcDirectory=Join-Path $packageRoot 'LAV Filters MVC Offline Add-on'
    $sevenZipPath=Join-Path $lavMvcDirectory '7zr-26.06.exe'
    $lavManifestPath=Join-Path (Split-Path $lavPath -Parent) 'LAV-Filters-FreeCodecs-Current.json'
    $lavTargetVersion=[version]'0.83.0.0'
    if(Test-Path -LiteralPath $lavManifestPath -PathType Leaf){
        try{$lavManifest=Get-Content -LiteralPath $lavManifestPath -Raw -ErrorAction Stop|ConvertFrom-Json -ErrorAction Stop;$parsedTarget=ConvertTo-LavInstalledVersion -VersionText ([string]$lavManifest.Version);if($parsedTarget -and $parsedTarget -gt $lavTargetVersion){$lavTargetVersion=$parsedTarget}}catch{Write-Log "[LAV Filters] Current version metadata could not be read; using the installer resource/version floor instead. $($_.Exception.Message)" 'WARN'}
    }
    if($lavCacheRecord -and [bool]$lavCacheRecord.Downloaded -and (Test-OneTimeAppCacheArtifact -Record $lavCacheRecord)){$pinnedLavVersion=ConvertTo-LavInstalledVersion -VersionText ([string]$lavCacheRecord.Version);if($pinnedLavVersion -and $pinnedLavVersion -gt $lavTargetVersion){$lavTargetVersion=$pinnedLavVersion}}
    if(Test-Path -LiteralPath $lavPath -PathType Leaf){
        try{$installerInfo=[Diagnostics.FileVersionInfo]::GetVersionInfo($lavPath);$installerVersionText=[string]$installerInfo.ProductVersion;if(-not $installerVersionText){$installerVersionText=[string]$installerInfo.FileVersion};$parsedInstallerVersion=ConvertTo-LavInstalledVersion -VersionText $installerVersionText;if($parsedInstallerVersion -and $parsedInstallerVersion -gt $lavTargetVersion){$lavTargetVersion=$parsedInstallerVersion}}catch{Write-Log "[LAV Filters] Could not read the downloaded installer version resource; resolved listing version $lavTargetVersion will be used." 'INFO'}
    }
    $lavRoots=Get-LavInstallationRoots -InstalledSoftware @($InstalledSoftware)
    $lavCoreState=Test-LavCoreComponentSet -Roots $lavRoots -TargetVersion $lavTargetVersion
    if($lavCoreState.Current -and -not $script:OverwriteExisting){Write-Log "[LAV Filters] x86/x64 Splitter, Audio and Video filters at '$($lavCoreState.Root)' meet the current resolved target v$lavTargetVersion; setup replay is skipped." 'OK'}
    else{
        if($script:OverwriteExisting -and $lavCoreState.Current){Write-Log '[LAV Filters] -Overwrite is enabled; replaying the current Free-Codecs installer over the existing component set without calling an uninstaller.' 'WARN'}
        elseif($lavCoreState.Complete){Write-Log "[LAV Filters] Existing filter files are older than current target v$lavTargetVersion or have unrecognized file versions: $(@($lavCoreState.Outdated)-join ', '). The archived current installer will update every supported component." 'STEP'}
        else{Write-Log "[LAV Filters] Core filter set is incomplete. Missing component file(s): $(@($lavCoreState.Missing)-join ', '). The archived current installer will run unattended with every supported Splitter/Audio/Video component." 'STEP'}
        if(-not (Test-Path -LiteralPath $lavPath -PathType Leaf)){
            Write-Log "[LAV Filters] Required archived installer is missing at '$lavPath'; LAV installation cannot be confirmed." 'ERROR'
            $script:LavFiltersStageFailed=$true
        }else{
            $lavComponents=@('lavsplitter32','lavaudio32','lavvideo32')
            if([Environment]::Is64BitOperatingSystem){$lavComponents+=@('lavsplitter64','lavaudio64','lavvideo64')}
            $lavArguments='/SP- /VERYSILENT /SUPPRESSMSGBOXES /NORESTART /TYPE=custom /COMPONENTS={0} /TASKS=""' -f ($lavComponents -join ',')
            $lavResult=Invoke-UnattendedInstaller -Label 'LAV Filters current Free-Codecs core component set' -Path $lavPath -Arguments $lavArguments -Mode 'InnoSetup'
            if(-not $lavResult.Installed){
                Write-Log '[LAV Filters] Unattended core setup did not report success; required LAV components remain unverified.' 'ERROR'
                $script:LavFiltersStageFailed=$true
            }else{
                $lavRoots=Get-LavInstallationRoots -InstalledSoftware @($InstalledSoftware)
                $lavCoreState=Test-LavCoreComponentSet -Roots $lavRoots -TargetVersion $lavTargetVersion
                if(-not $lavCoreState.Current){
                    Write-Log "[LAV Filters] Setup returned success but the required x86/x64 components are missing, older, or unrecognized. Missing: $(@($lavCoreState.Missing)-join ', '); outdated/unrecognized: $(@($lavCoreState.Outdated)-join ', ')." 'ERROR'
                    $script:LavFiltersStageFailed=$true
                }else{Write-Log "[LAV Filters] Required x86/x64 Splitter, Audio and Video filter files are verified at current target v$lavTargetVersion or newer at '$($lavCoreState.Root)'." 'OK'}
            }
        }
    }
    if(-not $script:LavFiltersStageFailed){
        $lavState=Test-LavFullComponentSet -Roots @($lavCoreState.Root)
        if(-not $lavState.Complete){
            if(Install-LavMvcPluginFromOfflineArchive -InstallRoot $lavCoreState.Root -PluginDirectory $lavMvcDirectory -SevenZipPath $sevenZipPath){
                $lavState=Test-LavFullComponentSet -Roots @($lavCoreState.Root)
                if(-not $lavState.Complete){Write-Log "[LAV Filters] The full filter and MVC component set remains incomplete: $(@($lavState.Missing)-join ', ')." 'ERROR';$script:LavFiltersStageFailed=$true}
            }else{$script:LavFiltersStageFailed=$true}
        }
        if(-not $script:LavFiltersStageFailed){
            Write-Log "[LAV Filters] Full x86/x64 Splitter, Audio and Video filters plus the offline H.264 MVC add-on are verified with the current or newer LAV build at '$($lavState.Root)'." 'OK'
            if(-not (Set-LavRequestedCodecPreferences)){$script:LavFiltersStageFailed=$true}
        }
    }

    $openCodecPath=Join-Path (Join-Path $packageRoot 'OpenCodec 64-bit') 'OpenCodecSetup64-Free-Codecs-current.exe'
    if(-not (Install-OpenCodecWithRequestedComponents -InstallerPath $openCodecPath)){$script:MediaPlaybackStageFailed=$true}

    $ffmpegCommand=Get-Command ffmpeg.exe -ErrorAction SilentlyContinue
    if($script:OverwriteExisting){
        $ffmpegCache=Join-Path $packageRoot 'FFmpeg WinGet Package'
        if($ffmpegCommand){Write-Log "[FFmpeg] -Overwrite is enabled. Existing FFmpeg at $($ffmpegCommand.Source) will be left intact while the archived package is reapplied in the Phreak Helper managed folder; no uninstaller is called." 'WARN'}
        if(-not (Install-ArchivedFfmpegPackage -CacheDirectory $ffmpegCache)){$script:MediaPlaybackStageFailed=$true}
    }
    elseif($ffmpegCommand){Write-Log "[FFmpeg] An ffmpeg command is already available at $($ffmpegCommand.Source); WinGet installation is skipped." 'OK'}
    elseif(-not $wingetPath){Write-Log '[FFmpeg] WinGet is unavailable. The archived package is retained; the existing media stage has no WinGet installation transaction to use.' 'WARN'}
    else{
        $wingetInstallArgs=@('install','--id','Gyan.FFmpeg','--exact','--source','winget','--accept-package-agreements','--accept-source-agreements','--disable-interactivity','--silent')
        $process=$null
        try{
            if($script:UnattendedRestartViolation){throw 'Installation blocked after an earlier restart-suppression violation.'}
            Write-Log '[FFmpeg] Installing the exact Gyan.FFmpeg WinGet package after its offline payload was archived.' 'STEP'
            $process=Start-Process -FilePath $wingetPath -ArgumentList $wingetInstallArgs -Wait -PassThru -NoNewWindow -ErrorAction Stop
            if([int]$process.ExitCode -in @(0,3010)){Write-Log "[FFmpeg] WinGet installation completed with exit code $($process.ExitCode)." 'OK';if([int]$process.ExitCode -eq 3010){$script:UnattendedRebootPending=$true}}
            elseif([int]$process.ExitCode -eq 1641){$script:UnattendedRestartViolation=$true;Write-Log '[FFmpeg] CRITICAL: WinGet reported that a restart was initiated despite restart permission being omitted. No later installer will be launched.' 'ERROR'}
            else{Write-Log "[FFmpeg] WinGet returned exit code $($process.ExitCode); attempting the archived ZIP as an offline fallback." 'WARN'}
        }catch{Write-Log "[FFmpeg] WinGet install transaction failed: $($_.Exception.Message). Attempting the archived ZIP as an offline fallback." 'WARN'}
        if(-not $script:UnattendedRestartViolation -and ($null -eq $process -or [int]$process.ExitCode -notin @(0,3010))){
            $ffmpegCache=Join-Path $packageRoot 'FFmpeg WinGet Package'
            $zip=@(Get-ChildItem -LiteralPath $ffmpegCache -Recurse -File -Filter '*.zip' -ErrorAction SilentlyContinue|Where-Object{$_.Length -gt 0}|Sort-Object LastWriteTime -Descending|Select-Object -First 1)
            if($zip.Count -gt 0){
                try{
                    $version=Get-OfflineArchiveFileVersion -Path $zip[0].FullName
                    if(-not $version){$version='current'}
                    $versionSafe=$version -replace '[^A-Za-z0-9._-]','_'
                    $installDirectory=Join-Path $env:ProgramFiles (Join-Path 'Phreak Helper\FFmpeg' $versionSafe)
                    New-Item -ItemType Directory -Force -Path $installDirectory|Out-Null
                    Expand-Archive -LiteralPath $zip[0].FullName -DestinationPath $installDirectory -Force -ErrorAction Stop
                    $ffmpegExe=@(Get-ChildItem -LiteralPath $installDirectory -Recurse -File -Filter 'ffmpeg.exe' -ErrorAction SilentlyContinue|Select-Object -First 1)
                    if($ffmpegExe.Count -eq 0){throw 'The archived FFmpeg ZIP did not contain ffmpeg.exe.'}
                    $binDirectory=[string]$ffmpegExe[0].DirectoryName
                    $machinePath=[Environment]::GetEnvironmentVariable('Path','Machine')
                    $pathEntries=@($machinePath -split ';'|Where-Object{$_ -and $_ -notmatch '(?i)\\Phreak Helper\\FFmpeg\\'})
                    if(@($pathEntries|Where-Object{[string]::Equals([string]$_,$binDirectory,[StringComparison]::OrdinalIgnoreCase)}).Count -eq 0){$pathEntries+=,$binDirectory;[Environment]::SetEnvironmentVariable('Path',($pathEntries -join ';'),'Machine')}
                    $env:Path="$binDirectory;$env:Path"
                    Write-Log "[FFmpeg] Installed from the archived WinGet ZIP after the WinGet transaction was unavailable. Added $binDirectory to the machine PATH." 'OK'
                }catch{Write-Log "[FFmpeg] Offline ZIP installation failed: $($_.Exception.Message)" 'ERROR';$script:MediaPlaybackStageFailed=$true}
            }else{Write-Log '[FFmpeg] No archived ZIP was available for offline installation.' 'ERROR';$script:MediaPlaybackStageFailed=$true}
        }
    }
    $madVrDirectory=Join-Path $packageRoot 'madVR'
    New-Item -ItemType Directory -Force -Path $madVrDirectory -ErrorAction Stop|Out-Null
    $madVrSetupPath=Join-Path $madVrDirectory 'madvr_Setup-Free-Codecs-current.exe'
    $madVrCacheRecord=Get-OneTimeAppCacheRecord -Text 'madVR installer'
    if($madVrCacheRecord -and [bool]$madVrCacheRecord.Downloaded -and (Test-OneTimeAppCacheArtifact -Record $madVrCacheRecord)){$madVrSetupPath=[string]$madVrCacheRecord.FilePath}
    $madVrManifestPath=Join-Path $madVrDirectory 'madVR-FreeCodecs-Current.json'
    $madVrVersion='current'
    $madVrUri='https://www.free-codecs.com/madvr_download.htm'
    if(Test-Path -LiteralPath $madVrManifestPath -PathType Leaf){
        try{$madVrManifest=Get-Content -LiteralPath $madVrManifestPath -Raw -ErrorAction Stop|ConvertFrom-Json -ErrorAction Stop;if([string]$madVrManifest.Version){$madVrVersion=[string]$madVrManifest.Version};if([string]$madVrManifest.Uri){$madVrUri=[string]$madVrManifest.Uri}}catch{Write-Log "[madVR] The current installer manifest could not be read; using the archived setup file. $($_.Exception.Message)" 'WARN'}
    }
    if($madVrCacheRecord -and [bool]$madVrCacheRecord.Downloaded -and (Test-OneTimeAppCacheArtifact -Record $madVrCacheRecord)){$madVrVersion=[string]$madVrCacheRecord.Version;$madVrUri=[string]$madVrCacheRecord.SourceUri}
    $madVrLabel="madVR $madVrVersion current installer from Free-Codecs (default settings; tray controller not launched)"
    $madVrPayloadType=Get-MadVRPayloadType -Path $madVrSetupPath
    if($madVrPayloadType -eq 'Archive'){
        $archiveInstalled=Install-MadVRArchive -ArchivePath $madVrSetupPath -Version $madVrVersion
        if($archiveInstalled){[void](Set-OneTimeAppCacheState -Text 'madVR installer' -Path $madVrSetupPath -Uri $madVrUri -Version $madVrVersion -Downloaded -Installed)}
        $madVrResult=[pscustomobject]@{Downloaded=$true;Installed=[bool]$archiveInstalled;ExitCode=$(if($archiveInstalled){0}else{$null});Path=$madVrSetupPath;Error=$(if($archiveInstalled){''}else{'ZIP extraction or DirectShow registration did not complete.'})}
    }elseif($madVrPayloadType -eq 'Installer'){
        $madVrResult=Invoke-OfficialDownloadAndInstall -Label $madVrLabel -Uri $madVrUri -Destination $madVrSetupPath -Arguments '/S' -Mode 'FreeCodecsMadVR' -Install
    }else{
        $madVrResult=[pscustomobject]@{Downloaded=$false;Installed=$false;ExitCode=$null;Path=$madVrSetupPath;Error='The offline payload did not validate as a Windows installer or madVR archive.'}
    }
    if(-not $madVrResult.Installed){
        $madVrExit=if($null -eq $madVrResult.ExitCode){'not launched'}else{[string]$madVrResult.ExitCode}
        $madVrDetail=if([string]$madVrResult.Error){[string]$madVrResult.Error}elseif([string]$madVrResult.Reason){[string]$madVrResult.Reason}elseif($madVrResult.AppCacheBlocked){'the pinned offline setup was unavailable or failed integrity verification'}elseif($madVrResult.DownloadBlocked){'the global download phase is complete and the required offline setup is missing'}elseif($madVrResult.Skipped){'the safety policy did not approve or launch this setup'}else{'the setup returned a non-success result'}
        Write-Log "[madVR] Unattended installation was not confirmed (exit code $madVrExit; detail: $madVrDetail; setup: $($madVrResult.Path)); the media stage remains incomplete." 'ERROR'
        $script:MediaPlaybackStageFailed=$true
    }else{
        $madVrRegistered=Get-MadVRRegisteredFilter
        if($madVrRegistered){
            Write-Log "[madVR] Current Free-Codecs build $madVrVersion is registered from '$($madVrRegistered.Path)'. Default setup choices were retained; madHcCtrl was not started and no tray tool was launched." 'OK'
        }else{
            Write-Log '[madVR] Setup returned success, but no registered madVR DirectShow filter was found; installation cannot be verified.' 'ERROR'
            $script:MediaPlaybackStageFailed=$true
        }
    }
    $mpcVrArchive=Join-Path (Join-Path $packageRoot 'MPC Video Renderer') 'MPCVR-Free-Codecs-current.zip'
    $mpcVrInstallRoot=Join-Path (Join-Path $packageRoot 'MPC Video Renderer') 'Installed MPC Video Renderer'
    if([Environment]::Is64BitOperatingSystem){if(-not (Invoke-ArchivedRendererRegistration -Label 'MPC Video Renderer latest Free-Codecs x64 build' -ArchivePath $mpcVrArchive -InstallRoot $mpcVrInstallRoot -InstallScriptName 'Install_MPCVR_64.cmd')){$script:MediaPlaybackStageFailed=$true}}
    else{Write-Log '[MPC Video Renderer] The requested x64 Install_MPCVR_64.cmd setup is not supported on a 32-bit operating system.' 'ERROR';$script:MediaPlaybackStageFailed=$true}
    if(-not (Set-WindowsSpeakerPlaybackFormatsToMaximum)){$script:MediaPlaybackStageFailed=$true}
    if(-not (Set-PotPlayerRequestedVideoPreferences)){$script:MediaPlaybackStageFailed=$true}
    return $true
}

function Install-DisplayTechnologySupport {
    Write-Log 'STAGE 09 - Applying supported Windows HDR display settings and installing HDR/Dolby Store components' 'STEP'
    $osVersion=[Environment]::OSVersion.Version
    if($osVersion.Major -ne 10){Write-Log "HDR/Dolby setup supports Windows 10/11 only; detected OS version $osVersion. Skipping display-specific steps." 'INFO';return [pscustomobject]@{Supported=$false;HdrEnabled=$false}}

    $windowsBuild=[int]$osVersion.Build
    try{$windowsBuild=[int](Get-ItemProperty -LiteralPath 'HKLM:\SOFTWARE\Microsoft\Windows NT\CurrentVersion' -Name CurrentBuildNumber -ErrorAction Stop).CurrentBuildNumber}catch{}
    $isWindows11=($windowsBuild -ge 22000)
    $winget=Get-Command winget.exe -ErrorAction SilentlyContinue
    $wingetPath=if($winget){[string]$winget.Source}else{''}
    $screenStoreRoot=Join-Path $script:DownloadRoot '06 Display Technology Store Packages'
    $storeComponents=@(
        [pscustomobject]@{Name='Dolby Vision Extensions';PackageId='9PLTG1LWPHLF';Folder='Dolby Vision Extensions';Pattern='(?i)Dolby.*Vision|DolbyVision'},
        [pscustomobject]@{Name='HEVC Video Extensions';PackageId='9N4WGH0Z6VHQ';Folder='HEVC Video Extensions';Pattern='(?i)HEVC'}
    )
    if($isWindows11){$storeComponents+=,[pscustomobject]@{Name='Windows HDR Calibration';PackageId='9N7F2SM5D1LR';Folder='Windows HDR Calibration';Pattern='(?i)HDRCalibration'}}
    foreach($component in $storeComponents){
        $componentCache=Join-Path $screenStoreRoot $component.Folder
        [void](Install-DisplayStoreComponent -PackageId $component.PackageId -Name $component.Name -CacheDirectory $componentCache -NamePattern $component.Pattern -WingetPath $wingetPath)
    }
    $dolbyVisionExtensionInstalled=Test-InstalledStorePackageByName -NamePattern '(?i)Dolby.*Vision|DolbyVision'
    if($dolbyVisionExtensionInstalled){Write-Log '[Dolby Vision] Dolby Vision Extensions is registered in the AppX inventory. Windows HDR is enabled where supported; Dolby Vision output still requires a compatible display, driver, decoder and content path.' 'OK'}
    else{Write-Log '[Dolby Vision] The extension package is not registered for this system. Its Store/offline installation was attempted; the script will not claim Dolby Vision output or force an unsupported display mode.' 'WARN'}
    if(-not $wingetPath){Write-Log 'WinGet is unavailable. Compatible Store payloads were checked in the portable archive; online Store downloads were skipped.' 'INFO'}
    Write-Log 'Display and GPU drivers are sourced through the earlier hardware-matched OEM/component catalogs. No generic Dolby Vision driver can add proprietary playback support to unsupported hardware.' 'INFO'

    $states=@()
    try{$states=@(Get-ActiveHdrDisplayStates)}catch{Write-Log "Windows could not query active HDR display capabilities: $($_.Exception.Message). No HDR state was changed." 'WARN';return [pscustomobject]@{Supported=$false;HdrEnabled=$false;DolbyVisionExtensionInstalled=$dolbyVisionExtensionInstalled}}
    foreach($queryFailure in @($states | Where-Object {[int]$_.QueryStatus -ne 0})){Write-Log "Windows HDR capability query failed for active display target $($queryFailure.TargetId) using $(if($queryFailure.HdrSpecificApi){'the Windows 11 HDR-specific API'}else{'the Advanced Color API'}) (Win32 code $($queryFailure.QueryStatus)); that display was left unchanged." 'WARN'}
    $capable=@($states | Where-Object {$_.HdrSupported})
    if($capable.Count -eq 0){
        Write-Log 'No active display path reports Windows Advanced Color/HDR10 support. Store components were still checked/cached above, but no HDR, HDR10+, or Dolby Vision mode was forced.' 'INFO'
        return [pscustomobject]@{Supported=$true;HdrEnabled=$false;HdrDisplayDetected=$false;DolbyVisionExtensionInstalled=$dolbyVisionExtensionInstalled}
    }
    foreach($display in $capable){
        if($display.HdrEnabled){Write-Log "HDR10 Advanced Color is already enabled on active display target $($display.TargetId)." 'OK';continue}
        if($display.ForceDisabled){Write-Log "Windows or the display driver currently force-disables HDR on target $($display.TargetId). The setting was not overridden." 'WARN';continue}
        try{
            $code=[PhreakDisplayConfigV942]::SetHdr($display.AdapterId,[uint32]$display.TargetId,$true,[uint32]$windowsBuild)
            if($code -eq 0){Write-Log "Enabled Windows HDR10 Advanced Color for supported active display target $($display.TargetId)." 'OK'}
            else{Write-Log "Windows rejected HDR enablement for display target $($display.TargetId) (Win32 code $code)." 'WARN'}
        }catch{Write-Log "Could not enable HDR for display target $($display.TargetId): $($_.Exception.Message)" 'WARN'}
    }
    try{$states=@(Get-ActiveHdrDisplayStates)}catch{$states=@();Write-Log "HDR display state could not be refreshed after the enable request: $($_.Exception.Message)" 'WARN'}
    $capable=@($states | Where-Object {$_.HdrSupported})
    $hdrEnabled=($capable.Count -gt 0 -and @($capable | Where-Object {-not $_.HdrEnabled}).Count -eq 0)
    if(-not $hdrEnabled){Write-Log 'No active HDR-capable display is currently in Windows HDR mode. Unsupported display settings were not forced and no Settings/calibration wizard was opened.' 'WARN'}
    try{$states=@(Get-ActiveHdrDisplayStates);$capable=@($states | Where-Object {$_.HdrSupported});$hdrEnabled=($capable.Count -gt 0 -and @($capable | Where-Object {-not $_.HdrEnabled}).Count -eq 0)}catch{}
    if($hdrEnabled){Write-Log 'Post-settings check confirms at least one HDR-capable active display is enabled in Windows Advanced Color.' 'OK'}
    else{Write-Log 'Post-settings check did not confirm an enabled HDR-capable display. No unsupported mode was forced.' 'INFO'}
    Write-Log 'Windows exposes the HDR10 Advanced Color state here; HDR10+ dynamic metadata depends on the GPU/driver, display, and app/game. There is no universal Windows HDR10+ plug-in or global HDR10+ toggle.' 'INFO'
    Write-Log 'Dolby Vision is selected only when the display/driver/content path supports it. Installing an extension cannot add Dolby Vision capability to unsupported hardware.' 'INFO'
    return [pscustomobject]@{Supported=$true;HdrEnabled=$hdrEnabled;HdrDisplayDetected=$true;DolbyVisionExtensionInstalled=$dolbyVisionExtensionInstalled}
}

function Install-ThrottleStopPortable {
    $version='9.7.3'
    $url='https://nl1-dl.techpowerup.com/files/ThrottleStop_9.7.3.zip'
    $sha='7B5E1A650A845CDAB200BD6A7766D8F56AE458F633A6F2F3DF5A9EC72847098A'
    $dir=Join-Path $script:DownloadRoot '08 Utilities\ThrottleStop'
    $zip=Join-Path $dir "ThrottleStop_$version.zip"
    $extract=Join-Path $dir "ThrottleStop $version"
    New-Item -ItemType Directory -Force -Path $dir|Out-Null
    Write-Log "STAGE 10 - Downloading the current TechPowerUp ThrottleStop $version package into the portable Desktop archive." 'STEP'
    $ok=Invoke-FileDownloadWithProgress -Uri $url -Destination $zip -Label "ThrottleStop $version" -ExpectedSHA256 $sha -ExpectedVersion $version
    if(-not $ok){Write-Log 'ThrottleStop archive is unavailable or did not pass its published SHA-256 check. It was not extracted.' 'WARN';return $false}
    try{
        $actual=(Get-FileHash -LiteralPath $zip -Algorithm SHA256 -ErrorAction Stop).Hash
        if($actual -ine $sha){throw "SHA-256 mismatch: expected $sha, received $actual"}
        $exe=Join-Path $extract 'ThrottleStop.exe'
        if(-not(Test-Path -LiteralPath $exe -PathType Leaf)){
            New-Item -ItemType Directory -Force -Path $extract|Out-Null
            Expand-Archive -LiteralPath $zip -DestinationPath $extract -Force -ErrorAction Stop
        }
        $exe=Get-ChildItem -LiteralPath $extract -Recurse -File -Filter 'ThrottleStop.exe' -ErrorAction SilentlyContinue|Select-Object -First 1
        if(-not $exe){throw 'Verified archive did not contain ThrottleStop.exe.'}
        Write-Log "ThrottleStop $version was extracted into the portable archive at $($exe.FullName). It was not auto-launched and no CPU tuning values were changed." 'OK'
        return $true
    }catch{Write-Log "ThrottleStop package could not be extracted: $($_.Exception.Message)" 'WARN';return $false}
}

function Get-GlobalContentHardwareFingerprint {
    param([object[]]$Devices=@(),[object[]]$AsusPackages=@(),[object[]]$InstalledDrivers=@(),[object[]]$InstalledSoftware=@())
    $deviceRows=@($Devices | Where-Object {$_} | ForEach-Object {('{0}|{1}' -f [string]$_.PNPDeviceID,[string]$_.Name)} | Sort-Object -Unique)
    $driverRows=@($InstalledDrivers | Where-Object {$_} | ForEach-Object {('{0}|{1}|{2}' -f [string]$_.DeviceID,[string]$_.DriverVersion,[string]$_.InfName)} | Sort-Object -Unique)
    $softwareRows=@($InstalledSoftware | Where-Object {$_} | ForEach-Object {('{0}|{1}|{2}' -f [string]$_.DisplayName,[string]$_.DisplayVersion,[string]$_.Publisher)} | Sort-Object -Unique)
    $catalogRows=@($AsusPackages | Where-Object {$_} | ForEach-Object {('{0}|{1}|{2}' -f [string]$_.Title,[string]$_.Version,[string]$_.DownloadUrl)} | Sort-Object -Unique)
    $payload=[ordered]@{Devices=$deviceRows;Drivers=$driverRows;Software=$softwareRows;ASUSCatalog=$catalogRows}|ConvertTo-Json -Depth 6 -Compress
    $sha=[Security.Cryptography.SHA256]::Create()
    try{return [BitConverter]::ToString($sha.ComputeHash([Text.Encoding]::UTF8.GetBytes($payload))).Replace('-','')}
    finally{$sha.Dispose()}
}

function Invoke-DownloadAllContentPhase {
    param([Parameter(Mandatory)]$Devices,[Parameter(Mandatory)]$AsusPackages,[Parameter(Mandatory)]$InstalledDrivers,[Parameter(Mandatory)]$InstalledSoftware)
    $AsusPackages=ConvertTo-PnPPackageQueueArray -Queue $AsusPackages
    $invalidAsusRows=@($AsusPackages|Where-Object{-not [string]$_.Title -or [string]$_.DownloadUrl -notmatch '^https?://'})
    if($invalidAsusRows.Count -gt 0){
        $script:OneTimeAppCacheBlockingFailure=$true
        foreach($invalidRow in $invalidAsusRows){Write-Log "ASUS catalog row '$([string]$invalidRow.Title)' has no valid HTTP(S) download URL; it cannot be downloaded or passed to an installer." 'ERROR'}
        return $false
    }
    $marker=Join-Path $DownloadRoot 'ALL-CONTENT-DOWNLOAD-COMPLETE.json'
    $reconcile=Join-Path $DownloadRoot 'GLOBAL-DOWNLOAD-RECONCILIATION-v90.json'
    $failureCsv=Join-Path $DownloadRoot 'GLOBAL-DOWNLOAD-FAILURES-v90.csv'
    $hardwareFingerprint=Get-GlobalContentHardwareFingerprint -Devices @($Devices) -AsusPackages @($AsusPackages) -InstalledDrivers @($InstalledDrivers) -InstalledSoftware @($InstalledSoftware)
    if(-not $script:AppCacheRoot){[void](Initialize-OneTimeAppCache)}
    $appCacheEntries=@(Get-OneTimeAppCacheEntries)
    $script:OneTimeAppCacheBlockingFailure=$false
    if($script:OneTimeAppCacheReadError){Write-Log 'GLOBAL CONTENT-DOWNLOAD PHASE BLOCKED: AppCache flags are unreadable; no targeted framework, NVIDIA, or AMD Radeon package will be downloaded.' 'ERROR';return $false}

    # Import exact successful package checkpoints from the immediately preceding
    # v94 resume ledger. This bridges existing installations into the new AppCache
    # without redownloading their already completed one-time categories.
    $priorResumeRows=@();try{$priorResumeRows=@(Read-PackageResumeState)}catch{}
    foreach($pkg in @($AsusPackages)){
        $oneTimeText="$($pkg.Category) $($pkg.Title) $($pkg.Description) $($pkg.DownloadUrl)"
        $oneTimeContext=Get-OneTimeAppCacheContext -Text $oneTimeText
        if(-not $oneTimeContext -or (Test-OneTimeAppCacheInstalled -Text $oneTimeText)){continue}
        $prior=@($priorResumeRows|Where-Object{
            ([string]$_.Title -ieq [string]$pkg.Title) -and
            ([string]$_.Version -eq [string]$pkg.Version) -and
            ([string]$_.InstallStatus -match '^Installed\((ForceReconciled|LedgerVerified|Detected|Legacy)')
        }|Select-Object -Last 1)
        if($prior.Count -gt 0 -and [string]$prior[0].LocalPath -and (Test-Path -LiteralPath ([string]$prior[0].LocalPath) -PathType Leaf)){
            [void](Set-OneTimeAppCacheState -Text $oneTimeText -Path ([string]$prior[0].LocalPath) -Uri ([string]$prior[0].DownloadUrl) -Version ([string]$prior[0].Version) -Downloaded -Installed)
            Write-Log "[$($pkg.Title)] Imported the prior verified installation checkpoint into AppCache; this category will not be downloaded or installed again." 'OK'
        }
    }
    foreach($pkg in @($AsusPackages)){
        $oneTimeText="$($pkg.Category) $($pkg.Title) $($pkg.Description) $($pkg.DownloadUrl)"
        $oneTimeRecord=Get-OneTimeAppCacheRecord -Text $oneTimeText
        if($oneTimeRecord -and [bool]$oneTimeRecord.Downloaded -and -not [bool]$oneTimeRecord.Installed -and -not (Test-OneTimeAppCacheArtifact -Record $oneTimeRecord)){
            $script:OneTimeAppCacheBlockingFailure=$true
            Write-Log "[$($pkg.Title)] AppCache's first-download flag points to a missing or changed file. The download phase will stop instead of fetching a replacement." 'ERROR'
        }
    }
    if($script:OneTimeAppCacheBlockingFailure){return $false}
    if($script:OverwriteExisting -and (Test-Path -LiteralPath $marker)){
        try{Remove-Item -LiteralPath $marker -Force -ErrorAction Stop;Write-Log '-Overwrite requests a fresh global source lookup and download reconciliation before package replay; the previous completion marker was invalidated.' 'WARN'}catch{Write-Log "-Overwrite could not invalidate the prior global content marker, so installation remains blocked: $($_.Exception.Message)" 'ERROR';return $false}
    }
    if(Test-Path -LiteralPath $marker){
        try{
            $prior=Get-Content -LiteralPath $marker -Raw -ErrorAction Stop | ConvertFrom-Json -ErrorAction Stop
            if($prior.Version -eq $Version -and $prior.Schema -eq $script:ContentCatalogSchema -and $prior.HardwareFingerprint -eq $hardwareFingerprint -and $prior.ReconciliationReport -and (Test-Path -LiteralPath ([string]$prior.ReconciliationReport))){
                $priorReport=Get-Content -LiteralPath ([string]$prior.ReconciliationReport) -Raw -ErrorAction Stop | ConvertFrom-Json -ErrorAction Stop
                if($priorReport.Passed -eq $true -and $priorReport.Schema -eq $script:ContentCatalogSchema -and $priorReport.HardwareFingerprint -eq $hardwareFingerprint){
                    Write-Log "GLOBAL CONTENT-DOWNLOAD PHASE: $($script:ContentCatalogSchema) schema, detected hardware, and passed reconciliation report verified at $marker. No download phase is repeated." 'OK'
                    [void](Send-PhreakHelperDiagnosticReport -ReportStage 'DownloadPhaseComplete' -RunStatus 'DownloadPhaseComplete' -ExitCode 0 -Reason 'The existing global download marker and reconciliation report passed verification before installation.' -Devices @($Devices) -InstalledDrivers @($InstalledDrivers) -Model $script:CurrentModel -OSInfo $script:CurrentOSInfo -BiosInfo $script:CurrentBiosInfo -RebootCount $script:CurrentRebootCount -UpdatePass $script:CurrentUpdatePass)
                    return $true
                }
            }
            Write-Log 'An older, schema-mismatched, hardware-mismatched, or incomplete global-download marker was found. It will not authorize installation; performing fresh reconciliation.' 'WARN'
        }catch{Write-Log "Existing global-download marker is unreadable and will not authorize installation: $($_.Exception.Message)" 'WARN'}
        Remove-Item -LiteralPath $marker -Force -ErrorAction SilentlyContinue
    }
    Write-Log 'STAGE 07A - GLOBAL CONTENT DOWNLOAD ONLY: every selected package is downloaded and independently reconciled before any rolling installer can execute.' 'STEP'
    Write-Log 'GLOBAL SAFETY GATE: any failed, missing, empty or hash-mismatched required download blocks the entire installation phase.' 'STEP'
    $script:DownloadAllContentMode=$true
    $script:GlobalDownloadLedger=@{}
    $script:GlobalDownloadHistory=@()
    $script:GlobalDownloadFailures=@()
    $ok=$false
    $stage='initialization'
    try {
        if($script:UPnPDevicesInstall){Write-Log 'PnP-only archive pass excludes all universal media players, codecs, and display/HDR packages.' 'INFO'}else{
            $stage='initial PnP-phase universal media playback and codec package archive'
            [void](Invoke-UniversalMediaPlaybackPackageStage -InstalledSoftware @($InstalledSoftware))
        }
        $stage='ASUS package archive'
        $asusDir=Join-Path $DownloadRoot '01 ASUS G635LW Official Packages';New-Item -ItemType Directory -Force -Path $asusDir|Out-Null
        foreach($pkg in $AsusPackages){
            $oneTimeText="$($pkg.Category) $($pkg.Title) $($pkg.Description) $($pkg.DownloadUrl)"
            $oneTimeRecord=Get-OneTimeAppCacheRecord -Text $oneTimeText
            if($oneTimeRecord -and [bool]$oneTimeRecord.Installed -and -not $script:OverwriteExisting -and -not $script:ForceOfflineInstall){
                Write-Log "[$($pkg.Title)] AppCache confirms this hardware-scoped package was already installed once; skipping download and preserving its first archived version." 'OK'
                continue
            }
            if($oneTimeRecord -and [bool]$oneTimeRecord.Downloaded){
                if(-not (Test-OneTimeAppCacheArtifact -Record $oneTimeRecord)){
                    $script:OneTimeAppCacheBlockingFailure=$true
                    Write-Log "[$($pkg.Title)] The pinned AppCache payload is missing or failed verification. No replacement download or overwrite will be attempted." 'ERROR'
                    continue
                }
                if([string]$oneTimeRecord.Version){$pkg.Version=[string]$oneTimeRecord.Version}
                if([string]$oneTimeRecord.SourceUri){$pkg.DownloadUrl=[string]$oneTimeRecord.SourceUri}
                $pkg.SHA256=[string]$oneTimeRecord.PublishedSHA256
                $pinnedPath=[string]$oneTimeRecord.FilePath
                $pinnedHash=[string]$oneTimeRecord.FileSHA256
                Register-GlobalDownloadResult -Uri ([string]$oneTimeRecord.SourceUri) -Destination $pinnedPath -Label "AppCache pinned $($pkg.Title) $($oneTimeRecord.Version)" -Succeeded $true -ExpectedSHA256 $pinnedHash
                Write-Log "[$($pkg.Title)] Reusing the first verified AppCache payload at $pinnedPath (version=$($oneTimeRecord.Version)); no request or overwrite." 'OK'
                continue
            }
            if(Test-PackageIsMicrosoftStoreApp -Package $pkg){
                $def=Get-StoreAppDefinitionForAsusPackage -Package $pkg
                if(-not $def){Write-Log "[$($pkg.Title)] Store application has no safe product-ID mapping. It remains explicitly deferred to the Store companion reconciliation stage." 'WARN';continue}
                $sd=Join-Path $asusDir ('Microsoft Store - '+(($def.Name) -replace '[\\/:*?"<>|]','_'));New-Item -ItemType Directory -Force -Path $sd|Out-Null
                $files=@(Get-ChildItem -LiteralPath $sd -Recurse -File -ErrorAction SilentlyContinue | Where-Object {$_.Extension -in '.msix','.msixbundle','.appx','.appxbundle','.appinstaller'})
                if($files.Count -gt 0){Write-Log "[$($def.Name)] Existing offline Store payload found; it will be reused if local deployment is supported." 'OK'}
                else{Write-Log "[$($def.Name)] Offline Store download explicitly deferred: Microsoft Store licensing uses the later interactive Store installation transaction." 'INFO'}
                continue
            }
            $dest=Get-PackageDestination -Package $pkg -AsusDirectory $asusDir
            $existing=Find-ExistingAsusPackage -Package $pkg -AsusDirectory $asusDir -PreferredPath $dest
            if($existing){$dest=$existing}
            $ready=$false
            if(Test-Path -LiteralPath $dest -PathType Leaf){
                try{$ready=((Get-Item -LiteralPath $dest).Length -gt 0);if([string]$pkg.SHA256 -match '^[A-Fa-f0-9]{64}$'){$ready=($ready -and (((Get-FileHash -LiteralPath $dest -Algorithm SHA256).Hash) -ieq ([string]$pkg.SHA256)))}}catch{$ready=$false}
            }
            if($ready){Register-GlobalDownloadResult -Uri ([string]$pkg.DownloadUrl) -Destination $dest -Label "ASUS $($pkg.Title) $($pkg.Version)" -Succeeded $true -ExpectedSHA256 ([string]$pkg.SHA256);[void](Set-OneTimeAppCacheState -Text "$($pkg.Category) $($pkg.Title) $($pkg.Description) $($pkg.DownloadUrl)" -Path $dest -Uri ([string]$pkg.DownloadUrl) -Version ([string]$pkg.Version) -ExpectedSHA256 ([string]$pkg.SHA256) -Downloaded);Write-Log "[ASUS DOWNLOAD ONLY] Already archived and verified: $($pkg.Title) $($pkg.Version)" 'OK'}
            else{[void](Invoke-FileDownloadWithProgress -Uri ([string]$pkg.DownloadUrl) -Destination $dest -Label "ASUS DOWNLOAD ONLY - $($pkg.Title) $($pkg.Version)" -ExpectedSHA256 ([string]$pkg.SHA256))}
        }
        $stage='official manufacturer driver-store pass'
        [void](Install-OfficialManufacturerDriverStorePass -Devices $Devices -AsusPackages $AsusPackages -InstalledDrivers $InstalledDrivers)
        $stage='device-associated manufacturer utilities'
        [void](Install-DeviceAssociatedManufacturerUtilities -Devices $Devices -InstalledSoftware $InstalledSoftware)
        $stage='official manufacturer fallbacks'
        [void](Install-OfficialManufacturerFallbacks -Devices $Devices -AsusPackages $AsusPackages -InstalledDrivers $InstalledDrivers -InstalledSoftware $InstalledSoftware)
        if($script:UPnPDevicesInstall){$stage='offline device-associated Store utility payloads';[void](Install-RelatedMicrosoftStoreApps -Devices $Devices -AsusPackages $AsusPackages)}
        if($script:HasG635LWCatalogMatch){
            $stage='final Armoury Crate/Aura content'
            [void](Install-FinalArmouryCrateAuraStage -Devices $Devices -AsusPackages $AsusPackages -InstalledSoftware $InstalledSoftware)
        } else {
            Write-Log 'Model-specific ASUS G635LW catalog packages are not selected for this system. The universal OEM and component-vendor phases continue.' 'INFO'
        }
        $stage='failure ledger export'
        $failureRows=@()
        foreach($h in $script:GlobalDownloadHistory){if($null -ne $h -and $h.Succeeded -eq $false){$failureRows += ,$h}}
        if($failureRows.Count -gt 0){$failureRows | Export-Csv -LiteralPath $failureCsv -NoTypeInformation -Encoding UTF8 -Force}
        $stage='final reconciliation'
        $ok=Invoke-GlobalDownloadReconciliation -ReportPath $reconcile -HardwareFingerprint $hardwareFingerprint
        if($script:OneTimeAppCacheBlockingFailure){$ok=$false;Write-Log 'GLOBAL DOWNLOAD RECONCILIATION FAILED: a previously pinned one-time AppCache payload could not be validated; replacement downloads remain blocked.' 'ERROR'}
        if($ok){
            $historyCount=[int]$script:GlobalDownloadHistory.Count
            $optionalStoreSummary='Display and universal media Store payloads are cached during the global phase when Microsoft Store source permits'
            if($script:UPnPDevicesInstall){$optionalStoreSummary='Only locally deployable hardware companions are in scope; online Store transactions are excluded'}
            [pscustomobject]@{Version=$Version;Schema=$script:ContentCatalogSchema;HardwareFingerprint=$hardwareFingerprint;Completed=(Get-Date).ToString('o');Rule='ALL REQUIRED CONTENT DOWNLOADED AND RECONCILED BEFORE INSTALLATION';ASUSPackages=[int]$AsusPackages.Count;ReconciliationReport=$reconcile;TrackedDownloadCount=[int]$script:GlobalDownloadLedger.Count;DownloadAttemptCount=$historyCount;OptionalStoreApps=$optionalStoreSummary}|ConvertTo-Json -Depth 8|Set-Content -LiteralPath $marker -Encoding UTF8 -ErrorAction Stop
            $script:AllContentDownloadMarker=$marker
            Write-Log "GLOBAL CONTENT-DOWNLOAD PHASE COMPLETE. Final reconciliation passed. Marker written: $marker" 'OK'
            [void](Send-PhreakHelperDiagnosticReport -ReportStage 'DownloadPhaseComplete' -RunStatus 'DownloadPhaseComplete' -ExitCode 0 -Reason 'The global download and reconciliation phase completed. Package installation has not started.' -Devices @($Devices) -InstalledDrivers @($InstalledDrivers) -Model $script:CurrentModel -OSInfo $script:CurrentOSInfo -BiosInfo $script:CurrentBiosInfo -RebootCount $script:CurrentRebootCount -UpdatePass $script:CurrentUpdatePass)
        }else{
            Write-Log 'GLOBAL CONTENT-DOWNLOAD PHASE FAILED FINAL RECONCILIATION. NO ROLLING INSTALLER WILL EXECUTE.' 'ERROR'
        }
    } catch {
        $err=$_.Exception.Message
        $line=$_.InvocationInfo.ScriptLineNumber
        $command=$_.InvocationInfo.Line
        Write-Log "GLOBAL CONTENT-DOWNLOAD PHASE failed during '$stage': $err | ScriptLine=$line | Command=$command" 'ERROR'
        $ok=$false
        try{[pscustomobject]@{Version=$Version;Schema=$script:ContentCatalogSchema;HardwareFingerprint=$hardwareFingerprint;Checked=(Get-Date).ToString('o');Passed=$false;FailedStage=$stage;FatalError=$err;ScriptLine=$line;Command=$command}|ConvertTo-Json -Depth 6|Set-Content -LiteralPath $reconcile -Encoding UTF8 -ErrorAction Stop}catch{}
    } finally {$script:DownloadAllContentMode=$false}
    return [bool]$ok
}

function Invoke-UPnPDevicesInstallRun {
    param(
        [Parameter(Mandatory)]$Model,
        [Parameter(Mandatory)]$OS,
        [Parameter(Mandatory)]$Bios,
        [Parameter(Mandatory)]$Devices,
        [Parameter(Mandatory)]$InstalledDrivers,
        [Parameter(Mandatory)]$InstalledSoftware,
        [int]$RebootCount=0,
        [int]$UpdatePass=0
    )

    Write-Log '-uPNPDevicesInstall: local Windows Plug and Play detection, hardware-matched archive, then unattended installation of supported packages.' 'STEP'
    Write-Log 'This is local Windows Plug and Play (PnP) detection, not UPnP network discovery. The present PnP device set includes connected USB VID/PID devices. The system model and available serial/service tag guide mapped OEM source lookup; package applicability is checked against the captured hardware baseline.' 'INFO'
    Write-Log 'Mode exclusions: no Windows Update policy, restore-point preparation, system power/display/audio setting changes, HDR/Dolby support, media/codecs, online Store install transactions, ThrottleStop, or external diagnostic reports. A one-shot resume task is created only for an automatic package-batch reboot.' 'INFO'

    Initialize-DownloadFolders
    if(-not (Initialize-OneTimeAppCache)){
        Write-Log 'PnP-only mode stopped because the local offline AppCache could not be initialized.' 'ERROR'
        [void](Wait-ForUserBeforeExit -ExitCode 5 -Reason 'The PnP-only offline AppCache could not be initialized.')
        return 5
    }
    if($script:OneTimeAppCacheReadError){
        Write-Log 'PnP-only mode stopped because the local AppCache state could not be read. No driver installer was started.' 'ERROR'
        [void](Wait-ForUserBeforeExit -ExitCode 5 -Reason 'The PnP-only AppCache state is unreadable.')
        return 5
    }
    $installCheckpoint=Get-PnPInstallCheckpoint
    if($script:ForceOfflineInstall){
        if(-not $Resume -or -not [string]$installCheckpoint.ForceRunId -or [string]$installCheckpoint.Status -eq 'Completed'){
            $installCheckpoint.ForceRunId=[guid]::NewGuid().ToString('N')
            $installCheckpoint.ForceCompletedPackages=@()
            [void](Save-PnPInstallCheckpoint -Checkpoint $installCheckpoint)
        }
        $script:PnPForceRunId=[string]$installCheckpoint.ForceRunId
        Write-Log "FORCE OFFLINE REPLAY enabled. Force run ID=$script:PnPForceRunId; prior cache/ledger completion skips are bypassed. Exact-version repairs are allowed only when live hardware/version matching is provable; newer or uncomparable installed drivers remain protected. Only this force run's successful payload hashes suppress duplicates after resume." 'WARN'
    }
    Write-Log "ProgramData PnP install checkpoint loaded: $script:PnPInstallCheckpointFile | completed payloads=$(@($installCheckpoint.CompletedPackages).Count) | installs since boot=$([int]$installCheckpoint.PackagesSinceReboot)." 'INFO'

    $asusCatalog=@()
    $reuseSavedQueue=([string]$installCheckpoint.Status -ne 'Completed' -and [string]$installCheckpoint.DeviceSetFingerprint -and [string]$installCheckpoint.PackageQueueFingerprint)
    $savedAsusQueue=ConvertTo-PnPPackageQueueArray -Queue $installCheckpoint.QueuedAsusPackages
    $invalidSavedAsusRows=@($savedAsusQueue|Where-Object{-not [string]$_.Title -or [string]$_.DownloadUrl -notmatch '^https?://'})
    if($invalidSavedAsusRows.Count -gt 0){Write-Log "Saved ASUS queue contains $($invalidSavedAsusRows.Count) row(s) without a valid title/download URL (including legacy collection wrappers); discarding the malformed queue and rebuilding from the official catalog." 'WARN';$reuseSavedQueue=$false;$savedAsusQueue=@()}
    if($reuseSavedQueue -and $script:HasG635LWCatalogMatch -and $savedAsusQueue.Count -gt 0){
        $asusCatalog=$savedAsusQueue
        Write-Log "Resuming the exact ASUS PnP package queue saved in ProgramData; no fresh model catalog lookup is required. Queue items=$($asusCatalog.Count)." 'OK'
    }elseif($script:HasG635LWCatalogMatch){$asusCatalog=ConvertTo-PnPPackageQueueArray -Queue (Get-AsusOfficialPackages)}
    $downloadReady=$false
    if($reuseSavedQueue -and (Test-PnPOfflineQueueReady -Devices @($Devices) -Packages @($asusCatalog))){
        $downloadReady=$true
        Write-Log 'ProgramData queue, live PnP device set, prior download marker, and reconciliation report are verified. Resuming directly from the offline archive without repeating web downloads.' 'OK'
    }else{$downloadReady=Invoke-DownloadAllContentPhase -Devices $Devices -AsusPackages $asusCatalog -InstalledDrivers $InstalledDrivers -InstalledSoftware $InstalledSoftware}
    if(-not $downloadReady){
        Write-Log 'PnP-only download/reconciliation gate failed. No driver or device-utility installer was launched.' 'ERROR'
        Save-State -RebootCount $RebootCount -UpdatePass $UpdatePass -PostDetectionComplete $true -RebootPending $false -AsusPackagePhaseComplete $false
        [void](Wait-ForUserBeforeExit -ExitCode 3 -Reason 'The PnP-only offline content phase did not pass reconciliation; no package installer was started.')
        return 3
    }
    Set-PnPInstallCheckpointCurrent -Status 'DownloadVerified' -Label 'Global device package set' -Path (Join-Path $DownloadRoot 'ALL-CONTENT-DOWNLOAD-COMPLETE.json') -SourceArchivePath $DownloadRoot
    if(-not (Save-PnPInstallPackageQueue -Packages @($asusCatalog))){
        Write-Log 'PnP-only mode stopped because the exact downloaded package queue could not be saved to ProgramData. No driver or device-utility installer was launched.' 'ERROR'
        [void](Wait-ForUserBeforeExit -ExitCode 5 -Reason 'The PnP package queue could not be checkpointed safely; no installation was started.')
        return 5
    }

    if($script:HasG635LWCatalogMatch){
        $asusResult=Install-AsusFullPackages -Devices $Devices -CatalogPackages $asusCatalog -InstalledDrivers $InstalledDrivers -InstalledSoftware $InstalledSoftware
        if($script:UnattendedRestartViolation -or ($asusResult -and $asusResult.StoppedForInstallerFailure)){
            Write-Log 'The model-specific package sequence stopped at an installer failure or restart-suppression violation. The offline archive and checkpoint are preserved; no scheduled resume task will be created.' 'ERROR'
            Save-State -RebootCount $RebootCount -UpdatePass $UpdatePass -PostDetectionComplete $true -RebootPending ([bool]$script:UnattendedRebootPending) -AsusPackagePhaseComplete $false
            [void](Wait-ForUserBeforeExit -ExitCode 2 -Reason 'A model-specific device package needs review; rerun -uPNPDevicesInstall after resolving it.')
            return 2
        }
    }
    if(Test-PnPBatchRebootPending){Save-State -RebootCount $RebootCount -UpdatePass $UpdatePass -PostDetectionComplete $true -RebootPending $true -AsusPackagePhaseComplete $false;[void](Wait-ForUserBeforeExit -ExitCode 4 -Reason 'Five successful package installs are saved, but automatic restart/resume could not be completed. Reboot manually, then rerun -uPNPDevicesInstall -Resume.');return 4}

    [void](Install-OfficialManufacturerDriverStorePass -Devices $Devices -AsusPackages $asusCatalog -InstalledDrivers $InstalledDrivers)
    if(Test-PnPBatchRebootPending){Save-State -RebootCount $RebootCount -UpdatePass $UpdatePass -PostDetectionComplete $true -RebootPending $true -AsusPackagePhaseComplete $false;[void](Wait-ForUserBeforeExit -ExitCode 4 -Reason 'The five-install reboot checkpoint is saved. Automatic restart/resume failed; reboot manually, then rerun -uPNPDevicesInstall -Resume.');return 4}
    [void](Install-DeviceAssociatedManufacturerUtilities -Devices $Devices -InstalledSoftware $InstalledSoftware)
    if(Test-PnPBatchRebootPending){Save-State -RebootCount $RebootCount -UpdatePass $UpdatePass -PostDetectionComplete $true -RebootPending $true -AsusPackagePhaseComplete $false;[void](Wait-ForUserBeforeExit -ExitCode 4 -Reason 'The five-install reboot checkpoint is saved. Automatic restart/resume failed; reboot manually, then rerun -uPNPDevicesInstall -Resume.');return 4}
    [void](Install-OfficialManufacturerFallbacks -Devices $Devices -AsusPackages $asusCatalog -InstalledDrivers $InstalledDrivers -InstalledSoftware $InstalledSoftware)
    if(Test-PnPBatchRebootPending){Save-State -RebootCount $RebootCount -UpdatePass $UpdatePass -PostDetectionComplete $true -RebootPending $true -AsusPackagePhaseComplete $false;[void](Wait-ForUserBeforeExit -ExitCode 4 -Reason 'The five-install reboot checkpoint is saved. Automatic restart/resume failed; reboot manually, then rerun -uPNPDevicesInstall -Resume.');return 4}
    [void](Install-RelatedMicrosoftStoreApps -Devices $Devices -AsusPackages $asusCatalog)
    if(Test-PnPBatchRebootPending){Save-State -RebootCount $RebootCount -UpdatePass $UpdatePass -PostDetectionComplete $true -RebootPending $true -AsusPackagePhaseComplete $false;[void](Wait-ForUserBeforeExit -ExitCode 4 -Reason 'The five-install reboot checkpoint is saved. Automatic restart/resume failed; reboot manually, then rerun -uPNPDevicesInstall -Resume.');return 4}
    if($script:HasG635LWCatalogMatch){[void](Install-FinalArmouryCrateAuraStage -Devices $Devices -AsusPackages $asusCatalog -InstalledSoftware $InstalledSoftware)}
    if(Test-PnPBatchRebootPending){Save-State -RebootCount $RebootCount -UpdatePass $UpdatePass -PostDetectionComplete $true -RebootPending $true -AsusPackagePhaseComplete $false;[void](Wait-ForUserBeforeExit -ExitCode 4 -Reason 'The five-install reboot checkpoint is saved. Automatic restart/resume failed; reboot manually, then rerun -uPNPDevicesInstall -Resume.');return 4}

    if($script:UnattendedRebootPending){
        $installCheckpoint=Get-PnPInstallCheckpoint;$installCheckpoint.RebootPending=$true;$installCheckpoint.Status='InstallerRequestedReboot';$script:PnPInstallBatchRebootRequired=$true
        [void](Save-PnPInstallCheckpoint -Checkpoint $installCheckpoint)
        [void](Invoke-PnPBatchRestart -Reason 'an installer requested a restart')
        [void](Wait-ForUserBeforeExit -ExitCode 4 -Reason 'An unattended installer requested a restart. Its ProgramData checkpoint is saved; restart manually and rerun -uPNPDevicesInstall -Resume.')
        return 4
    }

    $rebootPending=[bool]$script:UnattendedRebootPending
    if(Test-PendingSystemReboot){$rebootPending=$true}
    $installCheckpoint=Get-PnPInstallCheckpoint
    $completedHashes=@($installCheckpoint.CompletedPackages|ForEach-Object{[string]$_.Fingerprint})
    $checkpointFailures=@($installCheckpoint.Failures|Where-Object{-not $_.Fingerprint -or $completedHashes -notcontains [string]$_.Fingerprint})
    $resumeRows=@(Read-PackageResumeState)
    $packageGaps=@($resumeRows|Where-Object{[string]$_.InstallStatus -match '^(NoFullInstaller|NoSupportedInstaller|Skipped\(UnattendedNoRestartMode\)|Failed\(|Cancelled\(|InstallException|RestartSuppressionViolation)'})
    $incompleteLabels=@{}
    foreach($failure in $checkpointFailures){$failureKey=if([string]$failure.Label){[string]$failure.Label}else{[string]$failure.Fingerprint};if($failureKey){$incompleteLabels[$failureKey]=$true}}
    foreach($gap in $packageGaps){$gapKey=if([string]$gap.Title){[string]$gap.Title}else{[string]$gap.PackageKey};if($gapKey){$incompleteLabels[$gapKey]=$true}}
    $incompleteCount=$incompleteLabels.Count
    $installCheckpoint.Status=if($script:PnPInstallCheckpointWriteFailure){'CheckpointWriteFailure'}elseif($incompleteCount -gt 0){'CompletedWithUninstalledPackages'}else{'Completed'}
    $installCheckpoint.RebootPending=$false
    [void](Save-PnPInstallCheckpoint -Checkpoint $installCheckpoint)
    Save-State -RebootCount $RebootCount -UpdatePass $UpdatePass -PostDetectionComplete $true -RebootPending $rebootPending -AsusPackagePhaseComplete ($incompleteCount -eq 0)
    Write-FinalReport -Model $Model -OS $OS -Bios $Bios -Devices @($Devices) -InstalledDrivers @($InstalledDrivers) -RebootCount $RebootCount -UpdatePass $UpdatePass
    Remove-ResumeTask
    if($rebootPending){Write-Log 'Windows reports a pending restart outside the managed five-install/restart checkpoint. The script has not initiated an additional restart.' 'WARN'}
    if($incompleteCount -gt 0){Write-Log "PnP installation completed with $incompleteCount unresolved package/install record(s). Unsupported or failed payloads remain archived and are listed in the ProgramData checkpoint and package resume state." 'ERROR'}
    else{Write-Log 'PnP-only driver and device-utility workflow reached its completion checkpoint; all supported package installs were recorded.' 'OK'}
    $exitCode=if($script:UnattendedRestartViolation -or $script:PnPInstallCheckpointWriteFailure -or $incompleteCount -gt 0){2}else{0}
    $reason=if($incompleteCount -gt 0){"PnP install is incomplete: $incompleteCount package/install record(s) lack a verified successful installation."}elseif($rebootPending){'PnP packages completed; Windows reports a pending restart from another system component.'}else{'PnP driver/device-utility processing completed.'}
    [void](Wait-ForUserBeforeExit -ExitCode $exitCode -Reason $reason)
    return $exitCode
}

# ---------------- MAIN ----------------

function Set-MaximumAvailablePowerPlan {
    $powercfg = [System.IO.Path]::Combine([string]$env:SystemRoot,'System32\powercfg.exe')
    if (-not (Test-Path -LiteralPath $powercfg -PathType Leaf)) {
        Write-Log 'Windows powercfg.exe was not found. The current power plan will be left unchanged.' 'WARN'
        return $false
    }

    # Prefer the strongest standard Windows plan already installed. Do not create
    # plans or alter vendor-specific thermal/fan profiles when a plan is unavailable.
    $preferredPlans = @(
        [pscustomobject]@{Name='Ultimate Performance';Guid='e9a42b02-d5df-448d-aa00-03f14749eb61'}
        [pscustomobject]@{Name='High performance';Guid='8c5e7fda-e8bf-4a96-9a85-a6e23a8c635c'}
    )

    try {
        $listedPlans = @(& $powercfg /list 2>&1)
        $listExitCode = $LASTEXITCODE
        if ($listExitCode -ne 0) {
            throw "powercfg /list exited with code $listExitCode. $([string]::Join(' ',[string[]]$listedPlans))"
        }

        $availablePlanRecords = @(
            foreach ($line in $listedPlans) {
                $match = [regex]::Match([string]$line,'(?i)\b(?<guid>[0-9a-f]{8}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{12})\b')
                if ($match.Success) {
                    $nameMatch=[regex]::Match([string]$line,'\((?<name>[^)]+)\)')
                    [pscustomobject]@{Guid=$match.Groups['guid'].Value.ToLowerInvariant();Name=if($nameMatch.Success){$nameMatch.Groups['name'].Value.Trim()}else{'Windows power scheme'}}
                }
            }
        )
        $availableGuids=@($availablePlanRecords|ForEach-Object{[string]$_.Guid})

        $selectedPlan = $null
        foreach ($candidate in $preferredPlans) {
            if ($availableGuids -contains [string]$candidate.Guid) {
                $selectedPlan = $candidate
                break
            }
        }

        if ($null -eq $selectedPlan) {
            $namedPerformancePlans=@($availablePlanRecords|Where-Object{[string]$_.Name -match '(?i)ultimate|high.?performance|best.?performance|\bperformance\b|\bturbo\b|\bextreme\b' -and [string]$_.Name -notmatch '(?i)power.?saver'})
            if($namedPerformancePlans.Count -gt 0){
                $selectedPlan=$namedPerformancePlans|Sort-Object @{Expression={if([string]$_.Name -match '(?i)ultimate|extreme|turbo'){0}elseif([string]$_.Name -match '(?i)high|best'){1}else{2}}},@{Expression={[string]$_.Name}}|Select-Object -First 1
                Write-Log "Ultimate/High performance standard plans are not installed; selected the highest-ranked available performance scheme '$($selectedPlan.Name)'." 'INFO'
            }
        }

        if ($null -eq $selectedPlan) {
            $activePlanOutput = @(& $powercfg /getactivescheme 2>&1)
            $activePlanExitCode = $LASTEXITCODE
            $activePlanText = [string]::Join(' ',[string[]]$activePlanOutput)
            $activeGuidMatch=[regex]::Match($activePlanText,'(?i)\b(?<guid>[0-9a-f]{8}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{4}-[0-9a-f]{12})\b')
            if ($activePlanExitCode -eq 0 -and $activeGuidMatch.Success) {
                $activeGuid=$activeGuidMatch.Groups['guid'].Value.ToLowerInvariant()
                $selectedPlan=@($availablePlanRecords|Where-Object{[string]$_.Guid -eq $activeGuid}|Select-Object -First 1)
                if($selectedPlan.Count -gt 0){$selectedPlan=$selectedPlan[0]}
                else{$activeNameMatch=[regex]::Match($activePlanText,'\((?<name>[^)]+)\)');$selectedPlan=[pscustomobject]@{Guid=$activeGuid;Name=if($activeNameMatch.Success){$activeNameMatch.Groups['name'].Value.Trim()}else{'current Windows power scheme'}}}
                Write-Log "No higher-ranked performance scheme was available; applying Never timeouts to the existing active plan '$($selectedPlan.Name)' ($activePlanText)." 'WARN'
            } else {
                if($availablePlanRecords.Count -gt 0){$selectedPlan=$availablePlanRecords[0];Write-Log "No performance plan name or active plan could be identified; applying Never timeouts to the first available scheme '$($selectedPlan.Name)'." 'WARN'}
                else{Write-Log 'powercfg could not identify any available plan to configure. Continuing without changing power settings.' 'WARN';return $false}
            }
        }

        # Configure the selected highest-available performance plan itself so the
        # Windows Power & battery settings page shows Never for both power sources.
        $neverSettings=@(
            [pscustomobject]@{Name='display timeout';Subgroup='SUB_VIDEO';Setting='VIDEOIDLE'}
            [pscustomobject]@{Name='sleep timeout';Subgroup='SUB_SLEEP';Setting='STANDBYIDLE'}
            [pscustomobject]@{Name='disk idle timeout';Subgroup='SUB_DISK';Setting='DISKIDLE'}
        )
        foreach($setting in $neverSettings){
            $acOutput=@(& $powercfg /setacvalueindex ([string]$selectedPlan.Guid) $setting.Subgroup $setting.Setting 0 2>&1)
            $acExitCode=$LASTEXITCODE
            if($acExitCode -ne 0){throw "powercfg could not set the $($setting.Name) to Never while plugged in (exit code $acExitCode). $([string]::Join(' ',[string[]]$acOutput))"}
            $dcOutput=@(& $powercfg /setdcvalueindex ([string]$selectedPlan.Guid) $setting.Subgroup $setting.Setting 0 2>&1)
            $dcExitCode=$LASTEXITCODE
            if($dcExitCode -ne 0){throw "powercfg could not set the $($setting.Name) to Never while unplugged (exit code $dcExitCode). $([string]::Join(' ',[string[]]$dcOutput))"}

            $queryOutput=@(& $powercfg /query ([string]$selectedPlan.Guid) $setting.Subgroup $setting.Setting 2>&1)
            $queryExitCode=$LASTEXITCODE
            $queryText=[string]::Join("`n",[string[]]$queryOutput)
            if($queryExitCode -eq 0){
                $acMatch=[regex]::Match($queryText,'(?im)Current AC Power Setting Index:\s*0x(?<value>[0-9a-f]+)')
                $dcMatch=[regex]::Match($queryText,'(?im)Current DC Power Setting Index:\s*0x(?<value>[0-9a-f]+)')
                if($acMatch.Success -and [Convert]::ToInt64($acMatch.Groups['value'].Value,16) -ne 0){throw "The $($setting.Name) AC value did not verify as Never."}
                if($dcMatch.Success -and [Convert]::ToInt64($dcMatch.Groups['value'].Value,16) -ne 0){throw "The $($setting.Name) DC value did not verify as Never."}
                if(-not $acMatch.Success -or -not $dcMatch.Success){Write-Log "powercfg accepted the $($setting.Name) AC/DC settings, but its localized query output could not be parsed for a numeric verification." 'WARN'}
            }else{
                Write-Log "powercfg accepted the $($setting.Name) AC/DC settings, but the follow-up query failed: $([string]::Join(' ',[string[]]$queryOutput))" 'WARN'
            }
        }

        # Disable automatic Battery Saver / Energy Saver activation by setting its
        # documented charge threshold to zero on the selected plan. This is optional
        # because desktop systems and some OEM power plans do not expose the setting.
        try{
            $energyAc=@(& $powercfg /setacvalueindex ([string]$selectedPlan.Guid) 'SUB_ENERGYSAVER' 'ESBATTTHRESHOLD' 0 2>&1)
            $energyAcCode=$LASTEXITCODE
            $energyDc=@(& $powercfg /setdcvalueindex ([string]$selectedPlan.Guid) 'SUB_ENERGYSAVER' 'ESBATTTHRESHOLD' 0 2>&1)
            $energyDcCode=$LASTEXITCODE
            if($energyAcCode -eq 0 -and $energyDcCode -eq 0){Write-Log 'Disabled automatic Battery Saver/Energy Saver charge-threshold activation on both AC and DC for the selected plan (threshold 0%).' 'OK'}
            else{Write-Log "This plan or Windows edition did not accept the optional Battery/Energy Saver threshold setting (AC=$energyAcCode; DC=$energyDcCode). The maximum performance plan and timeout settings remain applied." 'INFO'}
        }catch{Write-Log "The optional automatic Battery/Energy Saver threshold could not be changed: $($_.Exception.Message). The maximum performance plan and timeout settings remain applied." 'INFO'}

        $setOutput = @(& $powercfg /setactive ([string]$selectedPlan.Guid) 2>&1)
        $setExitCode = $LASTEXITCODE
        if ($setExitCode -ne 0) {
            throw "powercfg could not activate $($selectedPlan.Name) (exit code $setExitCode). $([string]::Join(' ',[string[]]$setOutput))"
        }

        $verifiedOutput = @(& $powercfg /getactivescheme 2>&1)
        $verifyExitCode = $LASTEXITCODE
        $verifiedText = [string]::Join(' ',[string[]]$verifiedOutput)
        if ($verifyExitCode -ne 0 -or $verifiedText -notmatch ('(?i)' + [regex]::Escape([string]$selectedPlan.Guid))) {
            throw "The selected power plan could not be verified as active. $verifiedText"
        }

        Write-Log "Activated and verified the selected highest-available Windows power plan: $($selectedPlan.Name). It remains active after the installer exits; OEM-specific Turbo/thermal profiles are not changed." 'OK'
        Write-Log "Configured display-off, sleep/standby, and disk-idle timeouts to Never on both AC (plugged in) and DC (battery) for the selected plan." 'OK'
        return $true
    } catch {
        Write-Log "Could not set the maximum available Windows power plan. The installer will continue with the current plan. $($_.Exception.Message)" 'WARN'
        return $false
    }
}

function Set-PostDriverGraphicsDisplayPreferences {
    param([object[]]$Devices=@())
    Write-Log 'STAGE 09B - Applying post-driver Windows power, dynamic-refresh, and supported primary-display mode preferences.' 'STEP'

    # Re-apply after the display driver installation so the new adapter/driver cannot
    # leave Windows on a battery-saving plan selected during setup.
    [void](Set-MaximumAvailablePowerPlan)

    $windowsBuild=0
    try{$windowsBuild=[int](Get-ItemProperty -LiteralPath 'HKLM:\SOFTWARE\Microsoft\Windows NT\CurrentVersion' -Name CurrentBuildNumber -ErrorAction Stop).CurrentBuildNumber}catch{}
    if($windowsBuild -lt 1){$windowsBuild=[Environment]::OSVersion.Version.Build}
    try{$null=Get-ActiveHdrDisplayStates}catch{}
    if('PhreakDisplayConfigV942' -as [type]){
        try{
            $drrCode=[PhreakDisplayConfigV942]::DisableDynamicRefreshRate([uint32]$windowsBuild)
            if($drrCode -eq 0){Write-Log 'Windows Dynamic Refresh Rate was disabled on active display paths or was already off; the current physical refresh-rate mode is retained.' 'OK'}
            elseif($drrCode -eq 50){Write-Log 'Windows Dynamic Refresh Rate control is unavailable before Windows 11; no refresh-path setting was changed.' 'INFO'}
            else{Write-Log "Windows could not disable Dynamic Refresh Rate on all active display paths (Win32 code $drrCode). No display topology was replaced." 'WARN'}
        }catch{Write-Log "Windows Dynamic Refresh Rate could not be adjusted: $($_.Exception.Message)" 'WARN'}
    }else{Write-Log 'The Windows display-configuration API was unavailable; Dynamic Refresh Rate was left unchanged.' 'WARN'}

    if(-not ('PhreakDisplayModeV948' -as [type])){
        $modeSource=@'
using System;
using System.Collections.Generic;
using System.Runtime.InteropServices;

public static class PhreakDisplayModeV948 {
    [StructLayout(LayoutKind.Sequential, CharSet=CharSet.Unicode)]
    public struct DEVMODE {
        [MarshalAs(UnmanagedType.ByValTStr, SizeConst=32)] public string dmDeviceName;
        public ushort dmSpecVersion, dmDriverVersion, dmSize, dmDriverExtra;
        public uint dmFields;
        public int dmPositionX, dmPositionY, dmDisplayOrientation, dmDisplayFixedOutput;
        public short dmColor, dmDuplex, dmYResolution, dmTTOption, dmCollate;
        [MarshalAs(UnmanagedType.ByValTStr, SizeConst=32)] public string dmFormName;
        public ushort dmLogPixels;
        public uint dmBitsPerPel, dmPelsWidth, dmPelsHeight, dmDisplayFlags, dmDisplayFrequency;
        public uint dmICMMethod, dmICMIntent, dmMediaType, dmDitherType, dmReserved1, dmReserved2, dmPanningWidth, dmPanningHeight;
    }
    public sealed class DisplayMode {
        public uint Width, Height, BitsPerPixel, Frequency;
        public DEVMODE NativeMode;
    }
    [DllImport("user32.dll", EntryPoint="EnumDisplaySettingsExW", CharSet=CharSet.Unicode, SetLastError=true)]
    private static extern bool EnumDisplaySettingsEx(string deviceName, int modeNumber, ref DEVMODE mode, uint flags);
    [DllImport("user32.dll", EntryPoint="ChangeDisplaySettingsExW", CharSet=CharSet.Unicode, SetLastError=true)]
    private static extern int ChangeDisplaySettingsEx(string deviceName, ref DEVMODE mode, IntPtr hwnd, uint flags, IntPtr lParam);

    private static DisplayMode Wrap(DEVMODE mode) {
        return new DisplayMode { Width=mode.dmPelsWidth, Height=mode.dmPelsHeight, BitsPerPixel=mode.dmBitsPerPel, Frequency=mode.dmDisplayFrequency, NativeMode=mode };
    }
    public static DisplayMode GetCurrent() {
        DEVMODE mode = new DEVMODE(); mode.dmSize=(ushort)Marshal.SizeOf(typeof(DEVMODE));
        if (!EnumDisplaySettingsEx(null, -1, ref mode, 0)) return null;
        return Wrap(mode);
    }
    public static DisplayMode[] GetModes() {
        List<DisplayMode> result = new List<DisplayMode>();
        for (int index=0; index<4096; index++) {
            DEVMODE mode = new DEVMODE(); mode.dmSize=(ushort)Marshal.SizeOf(typeof(DEVMODE));
            if (!EnumDisplaySettingsEx(null, index, ref mode, 0)) break;
            if (mode.dmPelsWidth > 0 && mode.dmPelsHeight > 0) result.Add(Wrap(mode));
        }
        return result.ToArray();
    }
    public static int Apply(DisplayMode selected) {
        if (selected == null) return -1;
        DEVMODE mode=selected.NativeMode;
        mode.dmSize=(ushort)Marshal.SizeOf(typeof(DEVMODE));
        mode.dmFields |= 0x00040000u | 0x00080000u | 0x00100000u | 0x00400000u; // 32-bpp, width, height, refresh.
        int test=ChangeDisplaySettingsEx(null, ref mode, IntPtr.Zero, 0x00000002u, IntPtr.Zero); // CDS_TEST
        if (test != 0) return test;
        return ChangeDisplaySettingsEx(null, ref mode, IntPtr.Zero, 0x00000001u, IntPtr.Zero); // CDS_UPDATEREGISTRY
    }
}
'@
        try{Add-Type -TypeDefinition $modeSource -Language CSharp -ErrorAction Stop|Out-Null}
        catch{Write-Log "Windows display-mode helper could not be initialized: $($_.Exception.Message). Resolution and refresh rate remain unchanged." 'WARN';return $false}
    }

    try{
        $current=[PhreakDisplayModeV948]::GetCurrent()
        $allModes=@([PhreakDisplayModeV948]::GetModes()|Where-Object{[UInt32]$_.BitsPerPixel -ge 32 -and [UInt32]$_.Width -gt 0 -and [UInt32]$_.Height -gt 0})
        if(-not $current -or $allModes.Count -eq 0){Write-Log 'Windows did not return a usable mode list for the primary display. Resolution and refresh rate remain unchanged.' 'WARN';return $false}

        $families=@($Devices|ForEach-Object{Get-DeviceComponentFamily -Device $_}|Where-Object{$_}|Sort-Object -Unique)
        $hasIntelGraphics=($families -contains 'Intel Graphics')
        $hasNvidia=($families -contains 'NVIDIA Graphics')
        $hasAmd=($families -contains 'AMD Graphics')
        $ratio=[double]$current.Width/[Math]::Max(1,[double]$current.Height)
        $resolutionTargets=New-Object System.Collections.Generic.List[object]

        if($hasIntelGraphics){
            # On Intel display paths, honor the request to preserve the existing
            # desktop pixel resolution even when a second adapter is present.
            $resolutionTargets.Add([pscustomobject]@{Width=[UInt32]$current.Width;Height=[UInt32]$current.Height;Reason='preserve Intel/default resolution'})
            Write-Log 'Intel integrated graphics was detected. The current desktop pixel resolution will be preserved; only a higher refresh mode for that same resolution may be selected.' 'INFO'
        }elseif($hasNvidia -or $hasAmd){
            $fourK=@($allModes|Where-Object{[UInt32]$_.Width -eq 3840}|Sort-Object @{Expression={[Math]::Abs(([double]$_.Width/[Math]::Max(1,[double]$_.Height))-$ratio)}},@{Expression={[UInt32]$_.Height}})
            if($fourK.Count -gt 0){$resolutionTargets.Add([pscustomobject]@{Width=[UInt32]$fourK[0].Width;Height=[UInt32]$fourK[0].Height;Reason='3840-pixel DSR/VSR/native mode'})}
            $threeK=@($allModes|Where-Object{[UInt32]$_.Width -gt 2800 -and [UInt32]$_.Width -lt 3840}|Group-Object {('{0}x{1}' -f [UInt32]$_.Width,[UInt32]$_.Height)}|ForEach-Object{$_.Group[0]}|Sort-Object @{Expression={[UInt32]$_.Width}},@{Expression={[Math]::Abs(([double]$_.Width/[Math]::Max(1,[double]$_.Height))-$ratio)}},@{Expression={[UInt32]$_.Height}})
            foreach($mode in $threeK){
                if(@($resolutionTargets|Where-Object{$_.Width -eq [UInt32]$mode.Width -and $_.Height -eq [UInt32]$mode.Height}).Count -eq 0){$resolutionTargets.Add([pscustomobject]@{Width=[UInt32]$mode.Width;Height=[UInt32]$mode.Height;Reason='next available mode wider than 2800 and below 3840'})}
            }
            if($resolutionTargets.Count -eq 0){Write-Log 'No 3840-pixel or eligible greater-than-2800-and-below-3840 mode is exposed by the installed driver for the primary display. No DSR/VSR mode was fabricated.' 'INFO'}
            if(@($resolutionTargets|Where-Object{$_.Width -eq [UInt32]$current.Width -and $_.Height -eq [UInt32]$current.Height}).Count -eq 0){$resolutionTargets.Add([pscustomobject]@{Width=[UInt32]$current.Width;Height=[UInt32]$current.Height;Reason='current-mode fallback after preferred scaled modes were unavailable'})}
        }else{
            $resolutionTargets.Add([pscustomobject]@{Width=[UInt32]$current.Width;Height=[UInt32]$current.Height;Reason='preserve current resolution'})
        }

        $applied=$false
        foreach($target in $resolutionTargets){
            $sameResolution=@($allModes|Where-Object{[UInt32]$_.Width -eq [UInt32]$target.Width -and [UInt32]$_.Height -eq [UInt32]$target.Height -and [UInt32]$_.Frequency -gt 1}|Sort-Object @{Expression={[UInt32]$_.Frequency};Descending=$true})
            if($sameResolution.Count -eq 0){Write-Log "Primary display mode $($target.Width)x$($target.Height) has no explicit refresh-rate entry. Trying the next supported target, if any." 'INFO';continue}
            $selectedMode=$sameResolution[0]
            if([UInt32]$selectedMode.Width -eq [UInt32]$current.Width -and [UInt32]$selectedMode.Height -eq [UInt32]$current.Height -and [UInt32]$selectedMode.Frequency -eq [UInt32]$current.Frequency){
                Write-Log "Primary display is already at its highest enumerated refresh mode for $($target.Width)x$($target.Height): $($selectedMode.Frequency) Hz." 'OK'
                $applied=$true
                break
            }
            $applyCode=[PhreakDisplayModeV948]::Apply($selectedMode)
            if($applyCode -eq 0){
                $verified=[PhreakDisplayModeV948]::GetCurrent()
                if($verified -and [UInt32]$verified.Width -eq [UInt32]$target.Width -and [UInt32]$verified.Height -eq [UInt32]$target.Height -and [UInt32]$verified.Frequency -eq [UInt32]$selectedMode.Frequency){
                    Write-Log "Applied and verified primary display mode $($verified.Width)x$($verified.Height) at its highest enumerated refresh rate ($($verified.Frequency) Hz), using target: $($target.Reason)." 'OK'
                    $applied=$true
                    break
                }
                Write-Log "Windows accepted the primary display mode request but verification did not match $($target.Width)x$($target.Height) at $($selectedMode.Frequency) Hz. Trying the next supported target, if any." 'WARN'
            }else{Write-Log "Windows rejected primary display mode $($target.Width)x$($target.Height) at $($selectedMode.Frequency) Hz during its non-destructive mode check/application (code $applyCode). Trying the next supported target, if any." 'WARN'}
        }
        if(-not $applied){Write-Log 'No preferred high-resolution/high-refresh primary mode was applied. The current display mode remains in place.' 'WARN'}

        if($hasNvidia){Write-Log 'NVIDIA was detected. This routine does not write undocumented Control Panel profile values or force G-Sync, global frame-rate, anti-aliasing, anisotropic-filtering, power-management, or DSR controls. An enumerated 3840/3K mode is used only when the driver already exposes it.' 'WARN'}
        if($hasAmd){Write-Log 'AMD Radeon was detected. This routine does not write undocumented Adrenalin settings or force VSR, global frame-rate, anti-aliasing, anisotropic-filtering, or GPU power-tuning controls. An enumerated 3840/3K mode is used only when the driver already exposes it.' 'WARN'}
        if($hasIntelGraphics){Write-Log 'The default Windows GPU renderer preference is not changed. Windows exposes per-application GPU preferences rather than a safe cross-vendor system-wide discrete-adapter override.' 'INFO'}

        try{
            $displayStates=@(Get-ActiveHdrDisplayStates|Where-Object{[int]$_.QueryStatus -eq 0})
            foreach($display in $displayStates){Write-Log "Primary/active output color report: target=$($display.TargetId), HDR=$($display.HdrEnabled), encodingCode=$($display.ColorEncoding), bitsPerColorChannel=$($display.BitsPerColorChannel). Windows/vendor output color format is reported, not forced to YUV Rec.2020 or 10-bpc RGB when the display/driver does not expose a supported setter." 'INFO'}
        }catch{Write-Log "Active display output color depth/encoding could not be queried: $($_.Exception.Message)" 'INFO'}
        Write-Log 'Windows HDR/Advanced Color enablement remains capability-gated by the display driver and monitor. HDR Calibration is installed when Microsoft Store deployment is available; the calibration UI is not opened automatically.' 'INFO'
        Write-Log 'Auto HDR and NVIDIA G-Sync are vendor/Windows Settings controls without a supported universal system-wide setter in this script; they are left unchanged rather than modified through private registry values.' 'WARN'
        return $applied
    }catch{Write-Log "Post-driver display preference pass failed safely; the current primary mode was retained where no verified mode change completed. $($_.Exception.Message)" 'WARN';return $false}
}

Write-Log "Phreak-Helper $Version - selected run mode: -$($script:SelectedRunMode)" 'STEP'
if(-not $script:UPnPDevicesInstall){[void](Set-MaximumAvailablePowerPlan)}else{Write-Log 'Power-plan changes are skipped by -uPNPDevicesInstall.' 'INFO'}
Write-Log 'Use -Reset to clear installer checkpoint/state files and the scheduled resume task while preserving the portable offline archive. Installed drivers and software are not removed.' 'INFO'
Write-Log 'v42 deliberately keeps manually launched terminal sessions open after completion so the complete shell output can be reviewed.' 'INFO'
Write-Log 'v91 enforces download ledger tracking and independent final reconciliation before any rolling installer execution.' 'INFO'
Write-Log "Target OS architecture: $(Get-OSArchitecturePreference). ALL architecture variants are retained; package priority is x64 -> ARM64 -> x86 -> neutral/unspecified. Architecture is a priority, not an exclusion filter." 'INFO'
Write-Log 'The installer has no make/model allowlist. Mapped official OEM packages are attempted best-effort and selected only when they can be matched safely; regional portal limitations may leave devices without a package. BIOS/firmware flashing remains excluded from unattended execution.' 'INFO'
if ($Resume) {
    Write-Log 'Resumed after reboot; continuing directly with the saved post-detection installation checkpoint.' 'INFO'
    Remove-ResumeTask
    Write-Log 'Consumed the one-shot elevated logon resume task for this boot. It will be registered again only if another reboot checkpoint is required.' 'INFO'
}

$model=Initialize-SystemProfile
$script:CurrentModel=$model
$os=Get-OSInfo
$script:CurrentOSInfo=$os
$bios=Get-CimInstance Win32_BIOS
$script:CurrentBiosInfo=$bios
Write-Log "Detected BIOS: $($bios.SMBIOSBIOSVersion)"

$state=$null
if (Test-Path $StateFile) {
    try { $state=Get-Content $StateFile -Raw | ConvertFrom-Json } catch { $state=$null }
}

$rebootCount=if($state){[int]$state.RebootCount}else{0}
$updatePass=if($state){[int]$state.UpdatePass}else{0}
$script:CurrentRebootCount=$rebootCount
$script:CurrentUpdatePass=$updatePass
$postDetectionComplete=if($state){[bool]$state.PostDetectionComplete}else{$false}
$asusPackagePhaseComplete=if($state -and $null -ne $state.PSObject.Properties['AsusPackagePhaseComplete']){[bool]$state.AsusPackagePhaseComplete}else{$false}

# On the first run, do preparation only before hardware detection.
if (-not $postDetectionComplete -and -not $script:UPnPDevicesInstall) {
    Prepare-RestorePoint
    Prepare-Resume
}

# v33: perform the COMPLETE unbounded PnP scan exactly once at the start of each
# script invocation. After this point there is deliberately NO second PnP rescan and
# NO second hardware/driver/software inventory query during this invocation.
# If Windows reboots, the auto-resume starts a new invocation and therefore gets one
# fresh start-of-script baseline again.
Write-Log 'STAGE 06 - ONE-TIME HARDWARE BASELINE: starting the only unbounded PnP rescan for this script invocation.' 'STEP'
Invoke-PnpDeviceRescan
$devices=Get-HardwareInventory -Label 'STAGE 06 - One-time hardware detection after PnP rescan'
$script:CurrentLiveDevices=@($devices)

# This is the ONLY driver/software inventory captured for this invocation. It remains
# authoritative for the complete run; later installer phases do not rebuild it.
$installedDrivers=Get-InstalledDriverInventory
$script:CurrentInstalledDrivers=@($installedDrivers)
$installedSoftware=Get-InstalledSoftwareInventory
Write-Log "STAGE 06 complete: one unbounded PnP rescan and one authoritative hardware/driver/software baseline are complete. Hardware IDs from this baseline govern applicability." 'OK'
if($script:ForceReconcile){Write-Log 'FULL-MODE FORCE RECONCILIATION ENABLED: installed driver/software versions do not suppress an applicable package. Successful AppCache/install records suppress duplicate replay by default; restart requests remain deferred.' 'INFO'}
else{Write-Log 'PnP install version protection is enabled: a candidate is skipped when the captured matching driver/software version is equal or newer. Successful ProgramData payload hashes suppress duplicate launches after reboot.' 'INFO'}
    if($script:OverwriteExisting){Write-Log '-Overwrite ENABLED: installed-state and one-time completion skips are bypassed where an approved package installer supports in-place replay. No uninstaller command is invoked; each package installer retains control of its own repair/upgrade behavior.' 'WARN'}
Write-Log "Baseline counts: HardwareDevices=$($devices.Count) | InstalledDrivers=$($installedDrivers.Count) | InstalledSoftware=$($installedSoftware.Count). No later inventory refresh will occur until a new script invocation (including a manual-restart resume)." 'OK'

if($script:UPnPDevicesInstall){
    $modeExitCode=Invoke-UPnPDevicesInstallRun -Model $model -OS $os -Bios $bios -Devices @($devices) -InstalledDrivers @($installedDrivers) -InstalledSoftware @($installedSoftware) -RebootCount $rebootCount -UpdatePass $updatePass
    exit $modeExitCode
}

# Everything below this point is intentionally after hardware detection.
Initialize-DownloadFolders
if(-not (Initialize-OneTimeAppCache)){
    Write-Log 'The persistent Desktop AppCache folder could not be initialized. Stopping before any driver, framework, utility or package download.' 'ERROR'
    [void](Wait-ForUserBeforeExit -ExitCode 5 -Reason 'The one-time AppCache could not be initialized safely.')
    exit 5
}
$appCacheEntries=@(Get-OneTimeAppCacheEntries)
if($script:OneTimeAppCacheReadError){
    [void](Wait-ForUserBeforeExit -ExitCode 5 -Reason 'The one-time AppCache state file is unreadable; no targeted package was downloaded or overwritten.')
    exit 5
}
Write-Log "Persistent one-time package AppCache loaded: $($appCacheEntries.Count) hardware-scoped flag record(s) from $script:OneTimeAppCacheFile" 'INFO'

if(-not $script:HasG635LWCatalogMatch){
    Write-Log "STAGE 07 - BEST-EFFORT HARDWARE-MATCHED WORKFLOW for $($script:OemBrand) $($script:SystemModel). No make/model allowlist is applied; mapped official OEM routes and component-vendor sources are attempted where the portal exposes a package that can be associated safely." 'STEP'
    $genericAsusCatalog=@()
    if(-not (Invoke-DownloadAllContentPhase -Devices $devices -AsusPackages $genericAsusCatalog -InstalledDrivers $installedDrivers -InstalledSoftware $installedSoftware)){
        Write-Log 'FAIL-CLOSED: universal OEM content download/reconciliation did not pass; no driver or utility installation was started.' 'ERROR'
        Save-State -RebootCount $rebootCount -UpdatePass $updatePass -PostDetectionComplete $true -RebootPending $false -AsusPackagePhaseComplete $false
        [void](Wait-ForUserBeforeExit -ExitCode 3 -Reason 'The universal OEM content-download phase did not finish. No driver, package, installer, software or utility installation was started.')
        exit 3
    }

    $storePass=Install-RelatedMicrosoftStoreApps -Devices $devices -AsusPackages $genericAsusCatalog
    if([int]$storePass.Deferred -gt 0){
        Write-Log "$($storePass.Deferred) optional Store companion(s) were deferred. This is non-blocking; proceeding with official driver/OEM utility stages and preserving the diagnostic record." 'WARN'
    }

    Install-OfficialManufacturerDriverStorePass -Devices $devices -AsusPackages $genericAsusCatalog -InstalledDrivers $installedDrivers
    Install-DeviceAssociatedManufacturerUtilities -Devices $devices -InstalledSoftware $installedSoftware
    Install-OfficialManufacturerFallbacks -Devices $devices -AsusPackages $genericAsusCatalog -InstalledDrivers $installedDrivers -InstalledSoftware $installedSoftware
    [void](Install-DisplayTechnologySupport)
    [void](Set-PostDriverGraphicsDisplayPreferences -Devices @($devices))
    $mediaStageOk=Invoke-UniversalMediaPlaybackPackageStage -InstalledSoftware @($installedSoftware)
    if(-not $mediaStageOk){$script:MediaPlaybackStageFailed=$true}
    [void](Install-ThrottleStopPortable)

    Save-State -RebootCount $rebootCount -UpdatePass $updatePass -PostDetectionComplete $true -RebootPending $false -AsusPackagePhaseComplete $true
    $finalDevices=@($devices)
    $script:CurrentLiveDevices=@($finalDevices)
    $os=Get-OSInfo
    $script:CurrentOSInfo=$os
    $bios=Get-CimInstance Win32_BIOS
    $script:CurrentBiosInfo=$bios
    Write-FinalReport -Model $model -OS $os -Bios $bios -Devices $finalDevices -InstalledDrivers $installedDrivers -RebootCount $rebootCount -UpdatePass $updatePass
    Remove-ResumeTask
    $requiredMediaFailure=([bool]$script:LavFiltersStageFailed -or [bool]$script:MediaPlaybackStageFailed)
    $finalRunExitCode=if($requiredMediaFailure){2}else{0}
    $finalRunStatus=if($script:LavFiltersStageFailed){'FailedRequiredLAVFilters'}elseif($script:MediaPlaybackStageFailed){'FailedRequiredMediaPlayback'}else{'Completed'}
    $finalRunReason=if($script:LavFiltersStageFailed){'The required LAV Filters component set or requested codec settings could not be verified. Review the log and rerun after correcting the reported issue.'}elseif($script:MediaPlaybackStageFailed){'One or more required media downloads, renderer registrations, OpenCodec selections, FFmpeg installation, or PotPlayer preferences could not be verified. Review the log and rerun after correcting the reported issue.'}else{'The universal hardware-matched driver, companion software and utility stages reached their completion checkpoint.'}
    Write-Log $(if($requiredMediaFailure){'VERSION v94 UNIVERSAL RUN STOPPED: REQUIRED MEDIA PLAYBACK SETTINGS NOT VERIFIED'}else{'VERSION v94 UNIVERSAL HARDWARE-MATCHED RUN COMPLETE'}) $(if($requiredMediaFailure){'ERROR'}else{'STEP'})
    Write-Log "Logs: $LogDir"
    Write-Log "Driver/software archive: $DownloadRoot"
    Write-Log "Report: $ReportFile"
    [void](Send-PhreakHelperDiagnosticReport -ReportStage 'Exit' -RunStatus $finalRunStatus -ExitCode $finalRunExitCode -Reason $finalRunReason -Devices $finalDevices -InstalledDrivers $installedDrivers -Model $model -OSInfo $os -BiosInfo $bios -RebootCount $rebootCount -UpdatePass $updatePass)
    [void](Wait-ForUserBeforeExit -ExitCode $finalRunExitCode -Reason $finalRunReason)
    exit $finalRunExitCode
}

# The ASUS package phase has its OWN checkpoint. A deferred restart or an unsupported unattended installer
# must never set this to complete. On every subsequent invocation the package directory and
# ASUS-Package-Resume-State.json are checked first, and the first package not marked Installed
# is resumed. This is independent of the package installation counter.
$asusCatalog = @(Get-AsusOfficialPackages)
if(-not (Invoke-DownloadAllContentPhase -Devices $devices -AsusPackages $asusCatalog -InstalledDrivers $installedDrivers -InstalledSoftware $installedSoftware)){
    Write-Log 'FAIL-CLOSED: final global download reconciliation did not pass; rolling consecutive installer execution is prohibited.' 'ERROR'
    Save-State -RebootCount $rebootCount -UpdatePass $updatePass -PostDetectionComplete $true -RebootPending $false -AsusPackagePhaseComplete $false
    [void](Wait-ForUserBeforeExit -ExitCode 3 -Reason 'The global content-download phase did not finish. No driver, package, installer, software or utility installation was started.')
    exit 3
}
if (-not $asusPackagePhaseComplete) {
    Write-Log 'v53 ordering: MyASUS is deliberately deferred until immediately before the final Armoury Crate/Aura stage. It is NOT installed in the early ASUS package checkpoint.' 'INFO'

    $nvidiaAsusPackages=@($asusCatalog | Where-Object { (Test-PackageLooksLikeDriver -Package $_) -and (Get-PackageComponentFamily -Package $_) -eq 'NVIDIA Graphics' })
if(@($devices | Where-Object { (Get-DeviceComponentFamily -Device $_) -eq 'NVIDIA Graphics' }).Count -gt 0){
    if($nvidiaAsusPackages.Count -eq 0){
        Write-Log 'The ASUS catalog did not expose an NVIDIA package for detected NVIDIA hardware; the universal official NVIDIA driver profile remains eligible after device matching.' 'INFO'
    } else {
        Write-Log "The matching ASUS catalog exposed $($nvidiaAsusPackages.Count) NVIDIA graphics package candidate(s); OEM-matched candidates are considered before the universal official NVIDIA profile." 'INFO'
    }
}
$asusFullOutput = @(Install-AsusFullPackages -Devices $devices -CatalogPackages $asusCatalog -InstalledDrivers $installedDrivers -InstalledSoftware $installedSoftware)
    # Install-AsusFullPackages must return exactly one result object. Be defensive here because
    # PowerShell functions can accidentally emit pipeline values when a helper returns a collection.
    $asusFull = @($asusFullOutput | Where-Object { $_ -and $_.PSObject.Properties['RebootRequired'] }) | Select-Object -Last 1
    if(-not $asusFull) {
        Write-Log 'ASUS package installer returned no valid result object. The run is being stopped rather than treating a null/array value as a reboot flag.' 'ERROR'
        Save-State -RebootCount $rebootCount -UpdatePass $updatePass -PostDetectionComplete $true -RebootPending $false -AsusPackagePhaseComplete $false
        Remove-ResumeTask
        [void](Wait-ForUserBeforeExit -ExitCode 3 -Reason 'Required ASUS package preparation could not continue.')
        exit 3
    }

    Write-Log 'STAGE 07D - No hardware/driver/software re-detection is performed here. The original STAGE 06 baseline remains authoritative for this invocation.' 'INFO'

    if($asusFull.DeferredReboot){
        # Legacy compatibility: preserve the checkpoint and resume task if an older
        # serialized state reports a deferred reboot. The script never restarts Windows.
        $asusPackagePhaseComplete=$false
        $postDetectionComplete=$true
        Save-State -RebootCount $rebootCount -UpdatePass $updatePass -PostDetectionComplete $postDetectionComplete -RebootPending $true -AsusPackagePhaseComplete $false
        Register-ResumeTask
        Write-Log 'ASUS package phase has a legacy deferred-restart checkpoint. The elevated logon resume task is preserved; restart Windows manually when convenient. No restart prompt or automatic restart was issued.' 'INFO'
        [void](Wait-ForUserBeforeExit -ExitCode 0 -Reason 'A legacy checkpoint has a deferred restart. Restart Windows manually when convenient; the script did not restart the computer.')
        exit 0
    }

    if($asusFull.StoppedForInstallerFailure){
        # IMPORTANT: do not proceed to later ASUS packages or manufacturer utilities.
        # The exact cancelled/failed package remains the resume point and its downloaded file is retained.
        $asusPackagePhaseComplete=$false
        $postDetectionComplete=$true
        Save-State -RebootCount $rebootCount -UpdatePass $updatePass -PostDetectionComplete $postDetectionComplete -RebootPending $false -AsusPackagePhaseComplete $false
        Write-Log "ASUS package installation failed/cancelled at the current package boundary. The failed package remains the resume point and will not be skipped." 'WARN'
        Invoke-CriticalManufacturerUtilityCheckpoint -Devices $devices -AsusPackages $asusCatalog
        Remove-ResumeTask
        [void](Wait-ForUserBeforeExit -ExitCode 2 -Reason 'The ASUS package phase stopped at its current failed/cancelled checkpoint; the Desktop archive and resume state were preserved.')
        exit 2
    }

    $asusPackagePhaseComplete=[bool]$asusFull.Completed
    $postDetectionComplete=$true
    $asusRebootRequired=$false
    try { $asusRebootRequired=[System.Convert]::ToBoolean($asusFull.RebootRequired) } catch { $asusRebootRequired=$false; Write-Log "Could not convert ASUS reboot flag to Boolean; treating it as false. Value type: $($asusFull.RebootRequired.GetType().FullName)" 'WARN' }
    Save-State -RebootCount $rebootCount -UpdatePass $updatePass -PostDetectionComplete $postDetectionComplete -RebootPending $asusRebootRequired -AsusPackagePhaseComplete $asusPackagePhaseComplete

    if ($asusRebootRequired) {
        $rebootCount++
        Save-State -RebootCount $rebootCount -UpdatePass $updatePass -PostDetectionComplete $true -RebootPending $true -AsusPackagePhaseComplete $false
        $batchReady=Register-LogonResumeTask
        if(-not $batchReady){
            Write-Log 'ASUS package phase reports a reboot requirement, but automatic reboot is disabled. The checkpoint is preserved; no installer or script restart will be initiated.' 'ERROR'
        }else{
            Write-Log 'ASUS package phase reports a restart requirement. Automatic reboot is disabled; after you restart Windows manually, the saved elevated logon task will resume the package checkpoint.' 'WARN'
        }
        $script:UnattendedRebootPending=$true
        [void](Send-PhreakHelperDiagnosticReport -ReportStage 'RebootDeferred' -RunStatus 'RestartDeferred' -ExitCode 0 -Reason 'A package reported that a restart is required; automatic restart is disabled by unattended mode.' -Devices $devices -InstalledDrivers $installedDrivers -Model $model -OSInfo $os -BiosInfo $bios -RebootCount $rebootCount -UpdatePass $updatePass)
        [void](Wait-ForUserBeforeExit -ExitCode 0 -Reason 'A restart is pending. The script did not restart Windows; restart manually when ready to resume the saved package checkpoint.')
        exit 0
    }

    if($asusFull.DeferredStore){
        # Defensive compatibility path for a legacy Store-deferred checkpoint.
        # Store applications are optional and cannot keep the driver/package phase incomplete.
        $asusPackagePhaseComplete=[bool]$asusFull.Completed
        $postDetectionComplete=$true
        Save-State -RebootCount $rebootCount -UpdatePass $updatePass -PostDetectionComplete $true -RebootPending $false -AsusPackagePhaseComplete $asusPackagePhaseComplete
        Write-Log 'A legacy Store-deferred checkpoint was detected. Store companions are optional; continuing with manufacturer utilities and final ASUS executable work.' 'WARN'
        Write-Log 'STAGE 07C/07F - Continuing with the unchanged STAGE 06 hardware/driver/software baseline; no PnP rescan or inventory refresh is performed.' 'INFO'
        $storePass=Install-RelatedMicrosoftStoreApps -Devices $devices -AsusPackages $asusCatalog
        if([int]$storePass.Deferred -gt 0){
            Write-Log "$($storePass.Deferred) optional Store companion(s) remain deferred. Continuing with manufacturer drivers, utilities and final ASUS executable work; Store apps do not block completion." 'WARN'
        }
        Install-OfficialManufacturerDriverStorePass -Devices $devices -AsusPackages $asusCatalog -InstalledDrivers $installedDrivers
        Install-DeviceAssociatedManufacturerUtilities -Devices $devices -InstalledSoftware $installedSoftware
    Install-OfficialManufacturerFallbacks -Devices $devices -AsusPackages $asusCatalog -InstalledDrivers $installedDrivers -InstalledSoftware $installedSoftware
        $finalAsusOk=Install-FinalArmouryCrateAuraStage -Devices $devices -AsusPackages $asusCatalog -InstalledSoftware $installedSoftware
        if(-not $finalAsusOk){ Write-Log 'Final ASUS MyASUS/Armoury Crate/Aura stage did not complete;' 'ERROR'; [void](Wait-ForUserBeforeExit -ExitCode 2 -Reason 'The final ASUS software stage did not complete. The archive and state were preserved.'); exit 2 }
        Write-Log 'ASUS/manufacturer executable and utility work completed. Any unavailable Store companion remains optional and does not prevent the completion checkpoint.' 'OK'
    }
    elseif(-not $asusPackagePhaseComplete){
        Write-Log 'ASUS package phase did not reach a clean completion checkpoint. Running the critical Intel/NVIDIA executable utility checkpoint before stopping; the outstanding ASUS package remains the exact resume point.' 'WARN'
        Invoke-CriticalManufacturerUtilityCheckpoint -Devices $devices -AsusPackages $asusCatalog
        Save-State -RebootCount $rebootCount -UpdatePass $updatePass -PostDetectionComplete $true -RebootPending $false -AsusPackagePhaseComplete $false
        [void](Wait-ForUserBeforeExit -ExitCode 2 -Reason 'The ASUS package phase did not reach a clean completion checkpoint. The current package remains the resume point.')
        exit 2
    }

    else {
        # Only after every ASUS package checkpoint is complete do manufacturer driver-store
        # reconciliation and then manufacturer utilities/companions run.
        Write-Log 'STAGE 07C/07F - Using the unchanged STAGE 06 hardware/driver/software baseline; no PnP rescan or inventory refresh is performed.' 'INFO'
        $storePass=Install-RelatedMicrosoftStoreApps -Devices $devices -AsusPackages $asusCatalog
        if([int]$storePass.Deferred -gt 0){
            Write-Log "$($storePass.Deferred) optional Store companion(s) remain deferred. Continuing with manufacturer drivers, utilities and final ASUS executable work; Store apps do not block completion." 'WARN'
        }
        Install-OfficialManufacturerDriverStorePass -Devices $devices -AsusPackages $asusCatalog -InstalledDrivers $installedDrivers
        Install-DeviceAssociatedManufacturerUtilities -Devices $devices -InstalledSoftware $installedSoftware
        Install-OfficialManufacturerFallbacks -Devices $devices -AsusPackages $asusCatalog -InstalledDrivers $installedDrivers -InstalledSoftware $installedSoftware
        $finalAsusOk=Install-FinalArmouryCrateAuraStage -Devices $devices -AsusPackages $asusCatalog -InstalledSoftware $installedSoftware
        if(-not $finalAsusOk){ Write-Log 'Final ASUS MyASUS/Armoury Crate/Aura stage did not complete;' 'ERROR'; [void](Wait-ForUserBeforeExit -ExitCode 2 -Reason 'The final ASUS software stage did not complete. The archive and state were preserved.'); exit 2 }
        Write-Log 'ASUS full setup package phase, manufacturer fallback phase, and final Armoury Crate/Aura stage are complete.' 'OK'
    }
}
else {
    Write-Log 'ASUS package phase is already complete according to the persistent checkpoint; no ASUS package is downloaded or installed again.' 'OK'
    # The final Armoury/Aura stage is still run on a resumed invocation so it remains the last
    # ASUS software stage even when the main ASUS package phase was completed on an earlier boot.
    $resumeAsusCatalog=@(Get-AsusOfficialPackages)
    $finalAsusOk=Install-FinalArmouryCrateAuraStage -Devices $devices -AsusPackages $resumeAsusCatalog -InstalledSoftware $installedSoftware
    if(-not $finalAsusOk){ Write-Log 'Final ASUS MyASUS/Armoury Crate/Aura stage did not complete on resumed invocation.' 'ERROR'; [void](Wait-ForUserBeforeExit -ExitCode 2 -Reason 'The final ASUS software stage did not complete. The archive and state were preserved.'); exit 2 }
}

[void](Install-DisplayTechnologySupport)
[void](Set-PostDriverGraphicsDisplayPreferences -Devices @($devices))
$mediaStageOk=Invoke-UniversalMediaPlaybackPackageStage -InstalledSoftware @($installedSoftware)
if(-not $mediaStageOk){$script:MediaPlaybackStageFailed=$true}
[void](Install-ThrottleStopPortable)

Write-Log 'STAGE 08 - Final verification' 'STEP'
# v33 final verification uses the unchanged STAGE 06 hardware baseline. No second PnP
# scan or hardware/driver/software inventory query is permitted during this invocation.
$finalDevices=@($devices)
$script:CurrentLiveDevices=@($finalDevices)
$os=Get-OSInfo
$script:CurrentOSInfo=$os
$bios=Get-CimInstance Win32_BIOS
$script:CurrentBiosInfo=$bios
Write-Log 'STAGE 08 - Final verification is based on the original STAGE 06 one-time hardware baseline; no additional PnP or installed-state enumeration was performed.' 'INFO'

$finalRebootPending=[bool]$script:UnattendedRebootPending
if(Test-PendingSystemReboot){$finalRebootPending=$true}
Save-State -RebootCount $rebootCount -UpdatePass $updatePass -PostDetectionComplete $true -RebootPending $finalRebootPending -AsusPackagePhaseComplete $asusPackagePhaseComplete
if($finalRebootPending){Write-Log 'One or more packages require a Windows restart. The restart remains deferred; the script will not restart the computer.' 'WARN'}
Write-FinalReport -Model $model -OS $os -Bios $bios -Devices $finalDevices -InstalledDrivers $installedDrivers -RebootCount $rebootCount -UpdatePass $updatePass
Remove-ResumeTask
$requiredMediaFailure=([bool]$script:LavFiltersStageFailed -or [bool]$script:MediaPlaybackStageFailed)
$finalRunExitCode=if($requiredMediaFailure){2}else{0}
$finalRunStatus=if($script:LavFiltersStageFailed){'FailedRequiredLAVFilters'}elseif($script:MediaPlaybackStageFailed){'FailedRequiredMediaPlayback'}elseif($finalRebootPending){'CompletedRestartDeferred'}else{'Completed'}
$finalRunReason=if($script:LavFiltersStageFailed){'The required LAV Filters component set or requested codec settings could not be verified. Review the log and rerun after correcting the reported issue.'}elseif($script:MediaPlaybackStageFailed){'One or more required media downloads, renderer registrations, OpenCodec selections, FFmpeg installation, or PotPlayer preferences could not be verified. Review the log and rerun after correcting the reported issue.'}elseif($finalRebootPending){'Installer work reached its completion checkpoint; any required Windows restart is deferred.'}else{'All requested installer stages reached their completion checkpoint.'}
Write-Log $(if($requiredMediaFailure){'VERSION v94 RUN STOPPED: REQUIRED MEDIA PLAYBACK SETTINGS NOT VERIFIED'}else{'VERSION v94 RUN COMPLETE'}) $(if($requiredMediaFailure){'ERROR'}else{'STEP'})
Write-Log "Logs: $LogDir"
Write-Log "Driver/software archive: $DownloadRoot"
Write-Log "Report: $ReportFile"
[void](Send-PhreakHelperDiagnosticReport -ReportStage 'Exit' -RunStatus $finalRunStatus -ExitCode $finalRunExitCode -Reason $finalRunReason -Devices $finalDevices -InstalledDrivers $installedDrivers -Model $model -OSInfo $os -BiosInfo $bios -RebootCount $rebootCount -UpdatePass $updatePass)
[void](Wait-ForUserBeforeExit -ExitCode $finalRunExitCode -Reason ($finalRunReason+' The final verification report has been written.'))
exit $finalRunExitCode
