/*
 * Runs a program on Windows so that it can open nothing of the person's: in an AppContainer without capabilities, and in
 * a job. This is for Windows what `bwrap` is for Linux and `sandbox-exec` for macOS. `shell/lean.ts` uses it, and tries
 * at every start of the app whether it holds.
 *
 *   confine allow [--again] FOLDER...
 *       Lets programs in the container read these folders with everything in them. This takes a while, and is only done
 *       once for a folder, or `--again`.
 *   confine run [--write FOLDER] [--memory MEGABYTES] -- PROGRAM ARGUMENT...
 *       Runs the program with our own three streams, and ends with its exit code. It can write to the folder. If we are
 *       ended, so is everything that it has started.
 *
 * Every error ends this program before the other one runs. Nothing runs outside of the container.
 *
 * gcc -std=c11 -municode -O2 -Wall -Wextra -Werror -static confine.c -o confine.exe -luserenv -ladvapi32
 */
#define WIN32_LEAN_AND_MEAN
#define _WIN32_WINNT 0x0A00
#include <windows.h>
#include <aclapi.h>
#include <sddl.h>
#include <userenv.h>
#include <stdio.h>
#include <stdlib.h>
#include <wchar.h>

/* MinGW can be built so that it reads `*` in an argument as names of files. */
int _dowildcard = 0;

/* What `confine` itself ends with if it could not do its work. */
#define NOT_RUN 125
/* How many processes can run in the container at the same time */
#define PROCESSES 64
#define NAME L"com.loganmesh.distill.lean"

static void fail(const wchar_t *what, DWORD error) {
	fwprintf(stderr, L"confine: %ls (error 0x%08lx)\n", what, (unsigned long)error);
	exit(NOT_RUN);
}

static void need(BOOL is_so, const wchar_t *what) {
	if (!is_so) fail(what, GetLastError());
}

static void need_none(DWORD error, const wchar_t *what) {
	if (error != ERROR_SUCCESS) fail(what, error);
}

static void *allocate(size_t size) {
	void *memory = calloc(1, size);
	if (!memory) fail(L"No memory", ERROR_OUTOFMEMORY);
	return memory;
}

/* The name of the container, as Windows writes it in permissions. */
static PSID container(void) {
	PSID sid = NULL;
	HRESULT result = CreateAppContainerProfile(NAME, L"Distill: Lean", L"Checks the documents of Distill", NULL, 0, &sid);
	if (result == HRESULT_FROM_WIN32(ERROR_ALREADY_EXISTS))
		result = DeriveAppContainerSidFromAppContainerName(NAME, &sid);
	if (result < 0) fail(L"There is no container", (DWORD)result);
	return sid;
}

/*
 * Let the container do `rights` with `path`, and with all that is in there or will be. `is_again`: each file is given what it has
 * from its folder, also if nothing changes for the folder. A file that was moved there has not got it.
 */
static void allow(const wchar_t *path, PSID sid, DWORD rights, BOOL is_again) {
	PACL old = NULL, new = NULL;
	PSECURITY_DESCRIPTOR descriptor = NULL;
	need_none(GetNamedSecurityInfoW(path, SE_FILE_OBJECT, DACL_SECURITY_INFORMATION, NULL, NULL, &old, NULL, &descriptor), path);
	/* Everybody is allowed everything then, and a list with the container alone would lock out the person. */
	if (!old) fail(path, ERROR_INVALID_ACL);
	EXPLICIT_ACCESS_W access = {
		.grfAccessPermissions = rights,
		/* In place of what it was allowed before. */
		.grfAccessMode = SET_ACCESS,
		.grfInheritance = SUB_CONTAINERS_AND_OBJECTS_INHERIT,
		.Trustee = { .TrusteeForm = TRUSTEE_IS_SID, .TrusteeType = TRUSTEE_IS_WELL_KNOWN_GROUP, .ptstrName = (LPWSTR)sid },
	};
	need_none(SetEntriesInAclW(1, &access, old, &new), path);
	if (is_again)
		need_none(TreeResetNamedSecurityInfoW((LPWSTR)path, SE_FILE_OBJECT, DACL_SECURITY_INFORMATION, NULL, NULL, new, NULL, TRUE, NULL, ProgressInvokeNever, NULL), path);
	else need_none(SetNamedSecurityInfoW((LPWSTR)path, SE_FILE_OBJECT, DACL_SECURITY_INFORMATION, NULL, NULL, new, NULL), path);
	LocalFree(new);
	LocalFree(descriptor);
}

/*
 * That a folder is done is written into its own permissions, after everything in it. If we are ended halfway, or if an
 * update brings a new folder, it is not there. This entry is for the folder alone, and allows nothing that the other one
 * does not.
 */
static BOOL is_done(const wchar_t *path, PSID sid) {
	PACL acl = NULL;
	PSECURITY_DESCRIPTOR descriptor = NULL;
	BOOL found = FALSE;
	need_none(GetNamedSecurityInfoW(path, SE_FILE_OBJECT, DACL_SECURITY_INFORMATION, NULL, NULL, &acl, NULL, &descriptor), path);
	for (DWORD i = 0; acl && i < acl->AceCount && !found; i++) {
		ACCESS_ALLOWED_ACE *ace = NULL;
		if (!GetAce(acl, i, (LPVOID *)&ace)) break;
		found = ace->Header.AceType == ACCESS_ALLOWED_ACE_TYPE && ace->Header.AceFlags == 0 && EqualSid((PSID)&ace->SidStart, sid);
	}
	LocalFree(descriptor);
	return found;
}

static void set_done(const wchar_t *path, PSID sid) {
	PACL old = NULL;
	PSECURITY_DESCRIPTOR descriptor = NULL;
	need_none(GetNamedSecurityInfoW(path, SE_FILE_OBJECT, DACL_SECURITY_INFORMATION, NULL, NULL, &old, NULL, &descriptor), path);
	SECURITY_DESCRIPTOR_CONTROL control = 0;
	DWORD revision = 0;
	need(GetSecurityDescriptorControl(descriptor, &control, &revision), path);
	if (!old) fail(path, ERROR_INVALID_ACL);
	DWORD size = old->AclSize + sizeof(ACCESS_ALLOWED_ACE) + GetLengthSid(sid);
	PACL new = allocate(size);
	need(InitializeAcl(new, size, ACL_REVISION), path);
	/* Windows wants the entries of the object itself before those that it has from its folder. */
	BOOL is_added = FALSE;
	for (DWORD i = 0; i < old->AceCount; i++) {
		LPVOID ace = NULL;
		need(GetAce(old, i, &ace), path);
		if (!is_added && ((ACE_HEADER *)ace)->AceFlags & INHERITED_ACE) {
			need(AddAccessAllowedAceEx(new, ACL_REVISION, 0, FILE_READ_ATTRIBUTES, sid), path);
			is_added = TRUE;
		}
		need(AddAce(new, ACL_REVISION, MAXDWORD, ace, ((ACE_HEADER *)ace)->AceSize), path);
	}
	if (!is_added) need(AddAccessAllowedAceEx(new, ACL_REVISION, 0, FILE_READ_ATTRIBUTES, sid), path);
	SECURITY_DESCRIPTOR marked;
	need(InitializeSecurityDescriptor(&marked, SECURITY_DESCRIPTOR_REVISION), path);
	need(SetSecurityDescriptorDacl(&marked, TRUE, new, FALSE), path);
	/* Unlike `SetNamedSecurityInfo`, this leaves alone what is in the folder. It would take as long again. */
	const SECURITY_DESCRIPTOR_CONTROL inheritance = SE_DACL_AUTO_INHERITED | SE_DACL_AUTO_INHERIT_REQ;
	need(SetSecurityDescriptorControl(&marked, inheritance | SE_DACL_PROTECTED, inheritance | (control & SE_DACL_PROTECTED)), path);
	need(SetFileSecurityW(path, DACL_SECURITY_INFORMATION, &marked), path);
	free(new);
	LocalFree(descriptor);
}

/* Add an argument as `CommandLineToArgvW` and C programs read it. */
static void add_argument(wchar_t *line, size_t *length, const wchar_t *argument) {
	wchar_t *out = line + *length;
	if (*length > 0) *out++ = L' ';
	*out++ = L'"';
	for (const wchar_t *c = argument;; c++) {
		size_t slashes = 0;
		while (*c == L'\\') c++, slashes++;
		/* Backslashes only count as such before a quote, and there each needs another. */
		for (size_t i = 0; i < (*c == 0 || *c == L'"' ? 2 * slashes : slashes); i++) *out++ = L'\\';
		if (*c == 0) break;
		if (*c == L'"') *out++ = L'\\';
		*out++ = *c;
	}
	*out++ = L'"';
	*out = 0;
	*length = (size_t)(out - line);
}

static wchar_t *command_line(int count, wchar_t **arguments) {
	size_t size = 1, length = 0;
	for (int i = 0; i < count; i++) size += 2 * wcslen(arguments[i]) + 3;
	wchar_t *line = allocate(size * sizeof(wchar_t));
	for (int i = 0; i < count; i++) add_argument(line, &length, arguments[i]);
	return line;
}

/*
 * The job ends with its last handle, and that is ours alone. Nothing in it can leave it. It says nothing about the screen
 * and the clipboard: with such limits Windows does not start it inside of another job, and the app can be in one.
 */
static HANDLE create_job(SIZE_T memory) {
	HANDLE job = CreateJobObjectW(NULL, NULL);
	need(job != NULL, L"There is no job");
	JOBOBJECT_EXTENDED_LIMIT_INFORMATION limits = { 0 };
	limits.BasicLimitInformation.LimitFlags = JOB_OBJECT_LIMIT_KILL_ON_JOB_CLOSE | JOB_OBJECT_LIMIT_DIE_ON_UNHANDLED_EXCEPTION | JOB_OBJECT_LIMIT_ACTIVE_PROCESS;
	/* Lean has one process for each document and one that starts them. A document that starts more and more of them gets no further. */
	limits.BasicLimitInformation.ActiveProcessLimit = PROCESSES;
	if (memory) {
		limits.BasicLimitInformation.LimitFlags |= JOB_OBJECT_LIMIT_JOB_MEMORY;
		limits.JobMemoryLimit = memory;
	}
	need(SetInformationJobObject(job, JobObjectExtendedLimitInformation, &limits, sizeof limits), L"The job has no limits");
	return job;
}

static int run(PSID sid, SIZE_T memory, int count, wchar_t **arguments) {
	/* The program gets these three, and no other handle that we may have. */
	const DWORD names[3] = { STD_INPUT_HANDLE, STD_OUTPUT_HANDLE, STD_ERROR_HANDLE };
	HANDLE streams[3], passed[3];
	DWORD passed_count = 0;
	for (int i = 0; i < 3; i++) {
		streams[i] = GetStdHandle(names[i]);
		if (streams[i] == NULL || streams[i] == INVALID_HANDLE_VALUE) fail(L"A stream is missing", GetLastError());
		need(SetHandleInformation(streams[i], HANDLE_FLAG_INHERIT, HANDLE_FLAG_INHERIT), L"A stream cannot be passed on");
		BOOL is_new = TRUE;
		for (DWORD j = 0; j < passed_count; j++) is_new = is_new && passed[j] != streams[i];
		if (is_new) passed[passed_count++] = streams[i];
	}

	HANDLE job = create_job(memory);
	SECURITY_CAPABILITIES capabilities = { .AppContainerSid = sid };

	SIZE_T size = 0;
	InitializeProcThreadAttributeList(NULL, 3, 0, &size);
	LPPROC_THREAD_ATTRIBUTE_LIST attributes = allocate(size);
	need(InitializeProcThreadAttributeList(attributes, 3, 0, &size), L"The program cannot be described");
	need(UpdateProcThreadAttribute(attributes, 0, PROC_THREAD_ATTRIBUTE_SECURITY_CAPABILITIES, &capabilities, sizeof capabilities, NULL, NULL), L"The program cannot be put into the container");
	need(UpdateProcThreadAttribute(attributes, 0, PROC_THREAD_ATTRIBUTE_HANDLE_LIST, passed, passed_count * sizeof(HANDLE), NULL, NULL), L"The program cannot have our streams");
	/* From its first moment. It is not started and then put there. */
	need(UpdateProcThreadAttribute(attributes, 0, PROC_THREAD_ATTRIBUTE_JOB_LIST, &job, sizeof job, NULL, NULL), L"The program cannot be put into the job");

	STARTUPINFOEXW startup = {
		.StartupInfo = {
			.cb = sizeof startup,
			.dwFlags = STARTF_USESTDHANDLES,
			.hStdInput = streams[0],
			.hStdOutput = streams[1],
			.hStdError = streams[2],
		},
		.lpAttributeList = attributes,
	};
	PROCESS_INFORMATION process = { 0 };
	need(CreateProcessW(arguments[0], command_line(count, arguments), NULL, NULL, TRUE, EXTENDED_STARTUPINFO_PRESENT | CREATE_NO_WINDOW, NULL, NULL, &startup.StartupInfo, &process), L"The program does not start");
	/* Whoever reads what the program says has to see when it is over, and whoever writes to it, too. */
	for (DWORD i = 0; i < passed_count; i++) CloseHandle(passed[i]);
	CloseHandle(process.hThread);

	DWORD code = NOT_RUN;
	if (WaitForSingleObject(process.hProcess, INFINITE) != WAIT_OBJECT_0 || !GetExitCodeProcess(process.hProcess, &code)) code = NOT_RUN;
	/* What it has started and left behind ends with it. */
	TerminateJobObject(job, code);
	return (int)code;
}

static void wrong(void) {
	fwprintf(stderr, L"confine allow [--again] FOLDER...\nconfine run [--write FOLDER] [--memory MEGABYTES] -- PROGRAM ARGUMENT...\n");
	exit(NOT_RUN);
}

int wmain(int argc, wchar_t **argv) {
	if (argc < 2) wrong();
	if (!wcscmp(argv[1], L"allow")) {
		BOOL is_again = argc > 2 && !wcscmp(argv[2], L"--again");
		int first = is_again ? 3 : 2;
		if (first >= argc) wrong();
		PSID sid = container();
		for (int i = first; i < argc; i++) {
			if (!is_again && is_done(argv[i], sid)) continue;
			allow(argv[i], sid, FILE_GENERIC_READ | FILE_GENERIC_EXECUTE, is_again);
			set_done(argv[i], sid);
		}
		return 0;
	}
	if (wcscmp(argv[1], L"run")) wrong();
	const wchar_t *folder = NULL;
	SIZE_T memory = 0;
	int i = 2;
	for (; i < argc && wcscmp(argv[i], L"--"); i += 2) {
		if (i + 1 >= argc) wrong();
		if (!wcscmp(argv[i], L"--write")) folder = argv[i + 1];
		else if (!wcscmp(argv[i], L"--memory")) {
			wchar_t *end = NULL;
			unsigned long long megabytes = wcstoull(argv[i + 1], &end, 10);
			if (*end || megabytes == 0 || megabytes > 1024 * 1024) wrong();
			memory = (SIZE_T)(megabytes * 1024 * 1024);
		} else wrong();
	}
	if (i + 1 >= argc) wrong();
	PSID sid = container();
	if (folder) allow(folder, sid, FILE_GENERIC_READ | FILE_GENERIC_WRITE | FILE_GENERIC_EXECUTE | DELETE, FALSE);
	return run(sid, memory, argc - i - 1, argv + i + 1);
}
