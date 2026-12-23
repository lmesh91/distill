import type { ObjectId } from 'mongodb';

export type LevelType = 'guided' | 'hints' | 'from-scratch';
import type { VerificationTarget } from './submission';

export interface Level {
    _id?: ObjectId; // TODO: Potentially create NewLevel interface instead, and require this id
    parentId?: ObjectId; // for tree structure -> if not present, it is a root level
    order: number; // for siblings
    slug: string; // for stable url
    title: string;
    description: string;
    type: LevelType;
    statement: string;
    starterCode: string;
    lockedLines?: number[]; // 1-based lines of starterCode the user can't edit, e.g. `import Distill`
    expectedGoal?: string;
    targetProof?: string; // guided levels: the English proof the translation should match
    verification?: VerificationTarget;
    // the theorem in the Lean library that this level proves, e.g. `Distill.Levels.Demo.subset_rfl`.
    // `import Distill` makes it available everywhere, but a submission may only cite it once the
    // user has completed this level
    libraryTheorem?: string;
    hints?: string[];
    published: boolean;
    createdAt: Date;
    updatedAt: Date;
}
