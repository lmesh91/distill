export interface LeanDiagnostic {
	severity: 'error' | 'warning' | 'information';
	message: string;
	fileName?: string;
	/** Lean positions: one-based lines and zero-based columns. */
	position?: { line: number; column: number };
	endPosition?: { line: number; column: number };
}

/** Stored by trusted level authors; never accepted from a submission request. */
export interface VerificationTarget {
	theoremName: string;
	/** Complete Lean module with the target theorem, usually proved with `sorry`. */
	challengeSource: string;
}

export interface VerificationResult {
	accepted: boolean;
	compiled: boolean;
	diagnostics: LeanDiagnostic[];
	reason:
		| 'accepted'
		| 'diagnostics'
		| 'missing_theorem'
		| 'introduced_axioms'
		| 'unproved_theorems'
		| 'circular_proof'
		| 'disallowed_command'
		| 'verification_failed';
	verification: {
		theoremName: string;
		dependencies: string[];
		axioms: string[];
		introducedAxioms: string[];
		/** level theorems (`Level.libraryTheorem`) the proof cites, directly or through helpers */
		citedLevelTheorems?: string[];
		/** the cited level theorems whose levels the user hasn't completed (`unproved_theorems`) */
		unprovedTheorems?: string[];
		message?: string;
	} | null;
}
