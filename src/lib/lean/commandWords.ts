/**
 * What a command can start with in a document that imports Distill, before Lean has said it for the document that is open.
 * `lean/Tests/CommandWords.lean` compares this with what Lean says, and prints the right list if it is another one.
 */
const OF_LEAN = `
#check #check_assertions #check_failure #check_simp #check_tactic #check_tactic_failure #discr_tree_key #discr_tree_simp_key
#dump_async_env_state #eval #eval! #exit #grind_lint #guard #guard_expr #guard_msgs #guard_panic #import_path #info_trees #print
#reduce #show_deprecated_modules #synth #time #version #where #widget #with_exporting $ /-! /-- ? @[ abbrev assert_not_exists
assert_not_imported attribute axiom binder_predicate builtin_cbv_simproc builtin_cbv_simproc_decl builtin_cbv_simproc_pattern%
builtin_dsimproc builtin_dsimproc_decl builtin_grind_propagator builtin_initialize builtin_simproc builtin_simproc_decl
builtin_simproc_pattern% cbv_simproc cbv_simproc_decl cbv_simproc_pattern% class coinductive declare_bitwise_int_theorems
declare_bitwise_uint_theorems declare_command_config_elab declare_command_config_elab_legacy declare_config_elab
declare_config_elab_legacy declare_core_config_elab declare_decidable_int_quantifiers declare_decidable_uint_quantifiers
declare_eval_bin declare_eval_bin_bitwise declare_eval_bin_bool_pred declare_int_theorems declare_simp_like_tactic
declare_sint_simprocs declare_syntax_cat declare_term_config_elab declare_uint_simprocs declare_uint_theorems def
def_eval_config_item deprecated_module deprecated_syntax deriving distill distill_in_full docs_to_verso dsimproc dsimproc_decl
elab elab_rules elab_stx_quot end example export gen_injective_theorems% grind_annotated grind_pattern grind_propagator import
include inductive infix infixl infixr init_grind_norm init_quot initialize instance lean_form local macro macro_rules meta mutual
namespace noncomputable nonrec norm_cast_add_elim notation omit opaque open partial postfix prefer_lean prefix private
proof_method protected public recall recall? recommended_spelling register_builtin_option register_error_explanation
register_grind_attr register_label_attr register_linter_set register_option register_simp_attr register_sym_dsimp
register_sym_simp register_sym_simp_attr register_tactic_tag register_try?_tactic reprove reset_grind_attrs% run_cmd run_elab
run_meta scoped seal section set_library_suggestions set_option show_panel_widgets simproc simproc_decl simproc_pattern% structure
syntax tactic_extension tactic_internals test_extern theorem unif_hint universe unlock_limits unsafe unseal variable
with_weak_namespace wording
`;

/** What starts a file, goes on with a command on a line of its own, or is a command in most libraries */
const OTHERS = 'lemma proof where in module prelude';

export const COMMAND_WORDS: readonly string[] = `${OF_LEAN} ${OTHERS}`.trim().split(/\s+/);
