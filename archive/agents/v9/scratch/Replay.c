// Lean compiler output
// Module: Replay
// Imports: public import Init public meta import Init public import Lean
#include <lean/lean.h>
#if defined(__clang__)
#pragma clang diagnostic ignored "-Wunused-parameter"
#pragma clang diagnostic ignored "-Wunused-label"
#elif defined(__GNUC__) && !defined(__CLANG__)
#pragma GCC diagnostic ignored "-Wunused-parameter"
#pragma GCC diagnostic ignored "-Wunused-label"
#pragma GCC diagnostic ignored "-Wunused-but-set-variable"
#endif
#ifdef __cplusplus
extern "C" {
#endif
lean_object* lean_io_mono_ms_now();
lean_object* lean_nat_add(lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
lean_object* l_Nat_reprFast(lean_object*);
lean_object* lean_string_append(lean_object*, lean_object*);
lean_object* l_Lean_Name_str___override(lean_object*, lean_object*);
lean_object* l_Lean_Name_append(lean_object*, lean_object*);
uint8_t l_Lean_Environment_contains(lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_NameSet_insert(lean_object*, lean_object*);
lean_object* l_Lean_Name_mkStr2(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* lean_array_push(lean_object*, lean_object*);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
uint8_t l_Array_contains___at___00Lean_Linter_Coe_coeLinter_spec__4(lean_object*, lean_object*);
lean_object* l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(lean_object*, uint8_t);
size_t lean_usize_add(size_t, size_t);
lean_object* l_Lean_Environment_find_x3f(lean_object*, lean_object*, uint8_t);
lean_object* l_Lean_Name_mkStr1(lean_object*);
lean_object* l_mkPanicMessageWithDecl(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_panic___at___00__private_Lean_Compiler_LCNF_EmitC_0__Lean_Compiler_LCNF_emitMainFnIfNeeded_emitMainFn_spec__0(lean_object*);
lean_object* l_Lean_Expr_const___override(lean_object*, lean_object*);
uint8_t l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_NameMap_contains_spec__0___redArg(lean_object*, lean_object*);
lean_object* l_Lean_Environment_getModuleIdxFor_x3f(lean_object*, lean_object*);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
uint8_t l_Lean_ConstantInfo_isPartial(lean_object*);
lean_object* l_IO_println___at___00__private_Lean_Shell_0__Lean_ShellOptions_process_spec__3(lean_object*);
lean_object* lean_get_stdout();
uint8_t l_Lean_ConstantInfo_isUnsafe(lean_object*);
uint8_t l_Lean_Name_isPrefixOf(lean_object*, lean_object*);
uint8_t l_List_elem___at___00__private_Lean_Linter_DocsOnAlt_0__Lean_Linter_DocsOnAlt_docsOnAlt_spec__0(lean_object*, lean_object*);
lean_object* lean_array_uget(lean_object*, size_t);
lean_object* lean_array_uset(lean_object*, size_t, lean_object*);
lean_object* l_String_toName(lean_object*);
uint8_t lean_usize_dec_eq(size_t, size_t);
uint8_t lean_string_dec_eq(lean_object*, lean_object*);
lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_Linter_EnvLinter_sortResults_spec__2___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Compiler_LCNF_EmitC_0__Lean_Compiler_LCNF_Arg_toCString_spec__1___redArg(lean_object*, lean_object*, lean_object*);
lean_object* lean_mk_array(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* l_Lean_findSysroot(lean_object*);
lean_object* l_Lean_initSearchPath(lean_object*, lean_object*);
size_t lean_array_size(lean_object*);
lean_object* l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_EmitC_0__Lean_Compiler_LCNF_Arg_toCString_spec__0___redArg(lean_object*, lean_object*);
uint8_t l_instBEqOption_beq___at___00Lean_PostprocessTraces_ofClass_spec__0(lean_object*, lean_object*);
lean_object* l_Lean_Kernel_Environment_replay(lean_object*, lean_object*);
lean_object* lean_array_get_size(lean_object*);
lean_object* lean_io_error_to_string(lean_object*);
lean_object* lean_environment_find(lean_object*, lean_object*);
lean_object* l_Lean_ConstantInfo_name(lean_object*);
lean_object* l_Lean_ConstantInfo_type(lean_object*);
uint8_t lean_expr_eqv(lean_object*, lean_object*);
lean_object* l_Lean_mkEmptyEnvironment(uint32_t);
lean_object* lean_elab_environment_to_kernel_env(lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__8_spec__15(lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_array_get(lean_object*, lean_object*, lean_object*);
lean_object* lean_array_pop(lean_object*);
lean_object* l_Lean_ConstantInfo_getUsedConstantsAsSet(lean_object*);
extern lean_object* l_Lean_Options_empty;
lean_object* l_Lean_importModules(lean_object*, lean_object*, uint32_t, lean_object*, uint8_t, uint8_t, uint8_t, lean_object*);
lean_object* l_Lean_Environment_header(lean_object*);
lean_object* l_Lean_Environment_constants(lean_object*);
lean_object* l_Lean_SMap_toList___at___00__private_Lean_Elab_DocString_Builtin_0__Lean_Doc_getQualified_spec__1___redArg(lean_object*);
lean_object* l_List_lengthTR___redArg(lean_object*);
size_t lean_usize_of_nat(lean_object*);
lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_mkStateFromImportedEntries___at___00__private_Lean_LibrarySuggestions_SineQuaNon_0__Lean_LibrarySuggestions_SineQuaNon_initFn_00___x40_Lean_LibrarySuggestions_SineQuaNon_830398421____hygCtx___hyg_2__spec__0_spec__0(lean_object*, size_t, size_t, lean_object*);
lean_object* l_List_get_x21Internal___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_IO_FS_lines(lean_object*);
lean_object* lean_environment_add(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_kenvAdd___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00closureLoop_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00closureLoop_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_closureLoop___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 18, .m_capacity = 18, .m_length = 17, .m_data = "missing constant "};
static const lean_object* l_closureLoop___closed__0 = (const lean_object*)&l_closureLoop___closed__0_value;
LEAN_EXPORT lean_object* l_closureLoop(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_closureLoop___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_out(lean_object*);
LEAN_EXPORT lean_object* l_out___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_main___lam__0();
LEAN_EXPORT lean_object* l_main___lam__0___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00main_spec__0(size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00main_spec__0___boxed(lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Std_DTreeMap_Internal_Impl_forInStep___at___00Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__12_spec__15___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 21, .m_capacity = 21, .m_length = 20, .m_data = "PARTIAL in closure: "};
static const lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__12_spec__15___closed__0 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_forInStep___at___00Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__12_spec__15___closed__0_value;
static const lean_string_object l_Std_DTreeMap_Internal_Impl_forInStep___at___00Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__12_spec__15___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = " from "};
static const lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__12_spec__15___closed__1 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_forInStep___at___00Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__12_spec__15___closed__1_value;
static const lean_string_object l_Std_DTreeMap_Internal_Impl_forInStep___at___00Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__12_spec__15___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 20, .m_capacity = 20, .m_length = 19, .m_data = "UNSAFE in closure: "};
static const lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__12_spec__15___closed__2 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_forInStep___at___00Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__12_spec__15___closed__2_value;
static const lean_string_object l_Std_DTreeMap_Internal_Impl_forInStep___at___00Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__12_spec__15___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = ") from "};
static const lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__12_spec__15___closed__3 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_forInStep___at___00Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__12_spec__15___closed__3_value;
static const lean_string_object l_Std_DTreeMap_Internal_Impl_forInStep___at___00Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__12_spec__15___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "Erdos883"};
static const lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__12_spec__15___closed__4 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_forInStep___at___00Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__12_spec__15___closed__4_value;
static const lean_string_object l_Std_DTreeMap_Internal_Impl_forInStep___at___00Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__12_spec__15___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "AXIOM in closure: "};
static const lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__12_spec__15___closed__5 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_forInStep___at___00Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__12_spec__15___closed__5_value;
static const lean_string_object l_Std_DTreeMap_Internal_Impl_forInStep___at___00Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__12_spec__15___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = " (unsafe="};
static const lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__12_spec__15___closed__6 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_forInStep___at___00Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__12_spec__15___closed__6_value;
static const lean_string_object l_Std_DTreeMap_Internal_Impl_forInStep___at___00Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__12_spec__15___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "false"};
static const lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__12_spec__15___closed__7 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_forInStep___at___00Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__12_spec__15___closed__7_value;
static const lean_string_object l_Std_DTreeMap_Internal_Impl_forInStep___at___00Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__12_spec__15___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "true"};
static const lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__12_spec__15___closed__8 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_forInStep___at___00Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__12_spec__15___closed__8_value;
static const lean_ctor_object l_Std_DTreeMap_Internal_Impl_forInStep___at___00Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__12_spec__15___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Std_DTreeMap_Internal_Impl_forInStep___at___00Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__12_spec__15___closed__4_value),LEAN_SCALAR_PTR_LITERAL(71, 167, 217, 137, 85, 35, 143, 133)}};
static const lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__12_spec__15___closed__9 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_forInStep___at___00Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__12_spec__15___closed__9_value;
static const lean_string_object l_Std_DTreeMap_Internal_Impl_forInStep___at___00Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__12_spec__15___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 31, .m_capacity = 31, .m_length = 30, .m_data = "OPAQUE (Erdos883) in closure: "};
static const lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__12_spec__15___closed__10 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_forInStep___at___00Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__12_spec__15___closed__10_value;
static const lean_string_object l_Std_DTreeMap_Internal_Impl_forInStep___at___00Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__12_spec__15___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = " unsafe="};
static const lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__12_spec__15___closed__11 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_forInStep___at___00Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__12_spec__15___closed__11_value;
static const lean_string_object l_Std_DTreeMap_Internal_Impl_forInStep___at___00Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__12_spec__15___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "<main>"};
static const lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__12_spec__15___closed__12 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_forInStep___at___00Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__12_spec__15___closed__12_value;
static const lean_ctor_object l_Std_DTreeMap_Internal_Impl_forInStep___at___00Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__12_spec__15___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Std_DTreeMap_Internal_Impl_forInStep___at___00Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__12_spec__15___closed__12_value),LEAN_SCALAR_PTR_LITERAL(186, 55, 157, 177, 198, 140, 236, 231)}};
static const lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__12_spec__15___closed__13 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_forInStep___at___00Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__12_spec__15___closed__13_value;
static const lean_string_object l_Std_DTreeMap_Internal_Impl_forInStep___at___00Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__12_spec__15___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 26, .m_capacity = 26, .m_length = 25, .m_data = "Init.Data.Option.BasicAux"};
static const lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__12_spec__15___closed__14 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_forInStep___at___00Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__12_spec__15___closed__14_value;
static const lean_string_object l_Std_DTreeMap_Internal_Impl_forInStep___at___00Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__12_spec__15___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = "Option.get!"};
static const lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__12_spec__15___closed__15 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_forInStep___at___00Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__12_spec__15___closed__15_value;
static const lean_string_object l_Std_DTreeMap_Internal_Impl_forInStep___at___00Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__12_spec__15___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "value is none"};
static const lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__12_spec__15___closed__16 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_forInStep___at___00Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__12_spec__15___closed__16_value;
static lean_once_cell_t l_Std_DTreeMap_Internal_Impl_forInStep___at___00Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__12_spec__15___closed__17_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__12_spec__15___closed__17;
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__12_spec__15(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__12_spec__15___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__12(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__12___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__10___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 31, .m_capacity = 31, .m_length = 30, .m_data = "selected module not imported: "};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__10___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__10___closed__0_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__10(lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__10___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00main_spec__13___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00main_spec__13___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00main_spec__13___closed__0_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00main_spec__13(lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00main_spec__13___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00main_spec__1___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "rec_"};
static const lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00main_spec__1___redArg___closed__0 = (const lean_object*)&l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00main_spec__1___redArg___closed__0_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00main_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00main_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00main_spec__2___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00main_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_List_forIn_x27_loop___at___00main_spec__3___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*3 + 0, .m_other = 3, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1)),((lean_object*)(((size_t)(20) << 1) | 1)),((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* l_List_forIn_x27_loop___at___00main_spec__3___redArg___closed__0 = (const lean_object*)&l_List_forIn_x27_loop___at___00main_spec__3___redArg___closed__0_value;
static const lean_string_object l_List_forIn_x27_loop___at___00main_spec__3___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "rec"};
static const lean_object* l_List_forIn_x27_loop___at___00main_spec__3___redArg___closed__1 = (const lean_object*)&l_List_forIn_x27_loop___at___00main_spec__3___redArg___closed__1_value;
static const lean_ctor_object l_List_forIn_x27_loop___at___00main_spec__3___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_List_forIn_x27_loop___at___00main_spec__3___redArg___closed__1_value),LEAN_SCALAR_PTR_LITERAL(18, 106, 38, 217, 182, 144, 186, 220)}};
static const lean_object* l_List_forIn_x27_loop___at___00main_spec__3___redArg___closed__2 = (const lean_object*)&l_List_forIn_x27_loop___at___00main_spec__3___redArg___closed__2_value;
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00main_spec__3___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00main_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__4(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00main_spec__5___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00main_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__11_spec__13(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__11_spec__13___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__11(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__11___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__9___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "Quot"};
static const lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__9___closed__0 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__9___closed__0_value;
static const lean_ctor_object l_Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__9___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__9___closed__0_value),LEAN_SCALAR_PTR_LITERAL(91, 127, 250, 116, 111, 99, 160, 200)}};
static const lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__9___closed__1 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__9___closed__1_value;
static const lean_string_object l_Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__9___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "mk"};
static const lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__9___closed__2 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__9___closed__2_value;
static const lean_ctor_object l_Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__9___closed__3_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__9___closed__0_value),LEAN_SCALAR_PTR_LITERAL(91, 127, 250, 116, 111, 99, 160, 200)}};
static const lean_ctor_object l_Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__9___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__9___closed__3_value_aux_0),((lean_object*)&l_Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__9___closed__2_value),LEAN_SCALAR_PTR_LITERAL(255, 113, 137, 82, 82, 132, 58, 248)}};
static const lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__9___closed__3 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__9___closed__3_value;
static const lean_string_object l_Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__9___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "lift"};
static const lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__9___closed__4 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__9___closed__4_value;
static const lean_ctor_object l_Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__9___closed__5_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__9___closed__0_value),LEAN_SCALAR_PTR_LITERAL(91, 127, 250, 116, 111, 99, 160, 200)}};
static const lean_ctor_object l_Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__9___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__9___closed__5_value_aux_0),((lean_object*)&l_Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__9___closed__4_value),LEAN_SCALAR_PTR_LITERAL(91, 125, 38, 34, 222, 200, 201, 80)}};
static const lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__9___closed__5 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__9___closed__5_value;
static const lean_string_object l_Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__9___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "ind"};
static const lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__9___closed__6 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__9___closed__6_value;
static const lean_ctor_object l_Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__9___closed__7_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__9___closed__0_value),LEAN_SCALAR_PTR_LITERAL(91, 127, 250, 116, 111, 99, 160, 200)}};
static const lean_ctor_object l_Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__9___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__9___closed__7_value_aux_0),((lean_object*)&l_Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__9___closed__6_value),LEAN_SCALAR_PTR_LITERAL(150, 213, 121, 152, 109, 27, 137, 60)}};
static const lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__9___closed__7 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__9___closed__7_value;
static const lean_ctor_object l_Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__9___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__9___closed__7_value),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__9___closed__8 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__9___closed__8_value;
static const lean_ctor_object l_Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__9___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__9___closed__5_value),((lean_object*)&l_Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__9___closed__8_value)}};
static const lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__9___closed__9 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__9___closed__9_value;
static const lean_ctor_object l_Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__9___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__9___closed__3_value),((lean_object*)&l_Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__9___closed__9_value)}};
static const lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__9___closed__10 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__9___closed__10_value;
static const lean_ctor_object l_Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__9___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__9___closed__1_value),((lean_object*)&l_Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__9___closed__10_value)}};
static const lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__9___closed__11 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__9___closed__11_value;
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__9(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_array_object l_Std_DTreeMap_Internal_Impl_forInStep___at___00Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__8_spec__9___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__8_spec__9___closed__0 = (const lean_object*)&l_Std_DTreeMap_Internal_Impl_forInStep___at___00Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__8_spec__9___closed__0_value;
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__8_spec__9(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__8_spec__9___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__8(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__6___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "False"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__6___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__6___closed__0_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__6___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__6___closed__0_value),LEAN_SCALAR_PTR_LITERAL(227, 122, 176, 177, 50, 175, 152, 12)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__6___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__6___closed__1_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__6___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__6___closed__2;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__6___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = "TAMPERED "};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__6___closed__3 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__6___closed__3_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__6(lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__7_spec__7___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__7_spec__7___closed__0;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__7_spec__7___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__7_spec__7___closed__1;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__7_spec__7___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = ": "};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__7_spec__7___closed__2 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__7_spec__7___closed__2_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__7_spec__7___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "OK "};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__7_spec__7___closed__3 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__7_spec__7___closed__3_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__7_spec__7___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 24, .m_capacity = 24, .m_length = 23, .m_data = " constants replayed in "};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__7_spec__7___closed__4 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__7_spec__7___closed__4_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__7_spec__7___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = " ms"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__7_spec__7___closed__5 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__7_spec__7___closed__5_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__7_spec__7___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 27, .m_capacity = 27, .m_length = 26, .m_data = "KERNEL REJECTED in module "};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__7_spec__7___closed__6 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__7_spec__7___closed__6_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__7_spec__7___closed__7___boxed__const__1;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__7_spec__7___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__7_spec__7___closed__7;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__7_spec__7(lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__7_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__7(lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_main___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "DONE: "};
static const lean_object* l_main___closed__0 = (const lean_object*)&l_main___closed__0_value;
static const lean_string_object l_main___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 47, .m_capacity = 47, .m_length = 46, .m_data = " constants replayed through the kernel; total "};
static const lean_object* l_main___closed__1 = (const lean_object*)&l_main___closed__1_value;
static const lean_string_object l_main___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 31, .m_capacity = 31, .m_length = 30, .m_data = "root missing from replayed env"};
static const lean_object* l_main___closed__2 = (const lean_object*)&l_main___closed__2_value;
static const lean_string_object l_main___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "lean"};
static const lean_object* l_main___closed__3 = (const lean_object*)&l_main___closed__3_value;
static const lean_string_object l_main___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "root in replayed env: "};
static const lean_object* l_main___closed__4 = (const lean_object*)&l_main___closed__4_value;
static const lean_string_object l_main___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 19, .m_capacity = 19, .m_length = 18, .m_data = "; type identical: "};
static const lean_object* l_main___closed__5 = (const lean_object*)&l_main___closed__5_value;
static const lean_string_object l_main___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 29, .m_capacity = 29, .m_length = 28, .m_data = "Quot re-added through kernel"};
static const lean_object* l_main___closed__6 = (const lean_object*)&l_main___closed__6_value;
static const lean_string_object l_main___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 35, .m_capacity = 35, .m_length = 34, .m_data = " constants; base (unchecked) set: "};
static const lean_object* l_main___closed__7 = (const lean_object*)&l_main___closed__7_value;
static const lean_string_object l_main___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = "checked set S: "};
static const lean_object* l_main___closed__8 = (const lean_object*)&l_main___closed__8_value;
static const lean_string_object l_main___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = " modules"};
static const lean_object* l_main___closed__9 = (const lean_object*)&l_main___closed__9_value;
static const lean_string_object l_main___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 44, .m_capacity = 44, .m_length = 43, .m_data = "closure constants from Erdos883.* modules: "};
static const lean_object* l_main___closed__10 = (const lean_object*)&l_main___closed__10_value;
static const lean_string_object l_main___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = " in "};
static const lean_object* l_main___closed__11 = (const lean_object*)&l_main___closed__11_value;
static const lean_string_object l_main___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 11, .m_capacity = 11, .m_length = 10, .m_data = " constants"};
static const lean_object* l_main___closed__12 = (const lean_object*)&l_main___closed__12_value;
static const lean_string_object l_main___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "Final"};
static const lean_object* l_main___closed__13 = (const lean_object*)&l_main___closed__13_value;
static const lean_ctor_object l_main___closed__14_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Std_DTreeMap_Internal_Impl_forInStep___at___00Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__12_spec__15___closed__4_value),LEAN_SCALAR_PTR_LITERAL(71, 167, 217, 137, 85, 35, 143, 133)}};
static const lean_ctor_object l_main___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_main___closed__14_value_aux_0),((lean_object*)&l_main___closed__13_value),LEAN_SCALAR_PTR_LITERAL(103, 201, 167, 209, 70, 155, 179, 11)}};
static const lean_object* l_main___closed__14 = (const lean_object*)&l_main___closed__14_value;
static const lean_ctor_object l_main___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 8, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)&l_main___closed__14_value),LEAN_SCALAR_PTR_LITERAL(0, 1, 0, 0, 0, 0, 0, 0)}};
static const lean_object* l_main___closed__15 = (const lean_object*)&l_main___closed__15_value;
static const lean_array_object l_main___closed__16_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 246}, .m_size = 1, .m_capacity = 1, .m_data = {((lean_object*)&l_main___closed__15_value)}};
static const lean_object* l_main___closed__16 = (const lean_object*)&l_main___closed__16_value;
static const lean_array_object l_main___closed__17_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_main___closed__17 = (const lean_object*)&l_main___closed__17_value;
static const lean_string_object l_main___closed__18_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = "imported in "};
static const lean_object* l_main___closed__18 = (const lean_object*)&l_main___closed__18_value;
static const lean_string_object l_main___closed__19_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 15, .m_capacity = 15, .m_length = 14, .m_data = " ms; modules: "};
static const lean_object* l_main___closed__19 = (const lean_object*)&l_main___closed__19_value;
static const lean_string_object l_main___closed__20_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = "; constants: "};
static const lean_object* l_main___closed__20 = (const lean_object*)&l_main___closed__20_value;
static const lean_string_object l_main___closed__21_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "erdos883"};
static const lean_object* l_main___closed__21 = (const lean_object*)&l_main___closed__21_value;
static const lean_ctor_object l_main___closed__22_value_aux_0 = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_Std_DTreeMap_Internal_Impl_forInStep___at___00Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__12_spec__15___closed__4_value),LEAN_SCALAR_PTR_LITERAL(71, 167, 217, 137, 85, 35, 143, 133)}};
static const lean_ctor_object l_main___closed__22_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 8, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)&l_main___closed__22_value_aux_0),((lean_object*)&l_main___closed__21_value),LEAN_SCALAR_PTR_LITERAL(165, 24, 205, 211, 42, 209, 127, 168)}};
static const lean_object* l_main___closed__22 = (const lean_object*)&l_main___closed__22_value;
static const lean_array_object l_main___closed__23_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*1, .m_other = 0, .m_tag = 246}, .m_size = 1, .m_capacity = 1, .m_data = {((lean_object*)&l_main___closed__22_value)}};
static const lean_object* l_main___closed__23 = (const lean_object*)&l_main___closed__23_value;
static const lean_string_object l_main___closed__24_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 23, .m_capacity = 23, .m_length = 22, .m_data = "dependency closure of "};
static const lean_object* l_main___closed__24 = (const lean_object*)&l_main___closed__24_value;
static lean_once_cell_t l_main___closed__25_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_main___closed__25;
static lean_once_cell_t l_main___closed__26_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_main___closed__26;
static lean_once_cell_t l_main___closed__27_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_main___closed__27;
static const lean_array_object l_main___closed__28_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_main___closed__28 = (const lean_object*)&l_main___closed__28_value;
static const lean_string_object l_main___closed__29_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = "--tamper"};
static const lean_object* l_main___closed__29 = (const lean_object*)&l_main___closed__29_value;
LEAN_EXPORT lean_object* _lean_main(lean_object*);
LEAN_EXPORT lean_object* l_main___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00main_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00main_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00main_spec__2(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00main_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00main_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00main_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00main_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00main_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_kenvAdd___boxed(lean_object* v_env_3_, lean_object* v_c_4_){
_start:
{
lean_object* v_res_5_; 
v_res_5_ = lean_environment_add(v_env_3_, v_c_4_);
return v_res_5_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00closureLoop_spec__0(lean_object* v_seen_6_, lean_object* v_init_7_, lean_object* v_x_8_){
_start:
{
if (lean_obj_tag(v_x_8_) == 0)
{
lean_object* v_k_10_; lean_object* v_l_11_; lean_object* v_r_12_; lean_object* v___x_13_; lean_object* v_a_14_; lean_object* v_a_15_; uint8_t v___x_16_; 
v_k_10_ = lean_ctor_get(v_x_8_, 1);
lean_inc(v_k_10_);
v_l_11_ = lean_ctor_get(v_x_8_, 3);
lean_inc(v_l_11_);
v_r_12_ = lean_ctor_get(v_x_8_, 4);
lean_inc(v_r_12_);
lean_dec_ref_known(v_x_8_, 5);
v___x_13_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00closureLoop_spec__0(v_seen_6_, v_init_7_, v_l_11_);
v_a_14_ = lean_ctor_get(v___x_13_, 0);
lean_inc(v_a_14_);
lean_dec_ref(v___x_13_);
v_a_15_ = lean_ctor_get(v_a_14_, 0);
lean_inc(v_a_15_);
lean_dec(v_a_14_);
v___x_16_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_NameMap_contains_spec__0___redArg(v_k_10_, v_seen_6_);
if (v___x_16_ == 0)
{
lean_object* v___x_17_; 
v___x_17_ = lean_array_push(v_a_15_, v_k_10_);
v_init_7_ = v___x_17_;
v_x_8_ = v_r_12_;
goto _start;
}
else
{
lean_dec(v_k_10_);
v_init_7_ = v_a_15_;
v_x_8_ = v_r_12_;
goto _start;
}
}
else
{
lean_object* v___x_20_; lean_object* v___x_21_; 
v___x_20_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_20_, 0, v_init_7_);
v___x_21_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_21_, 0, v___x_20_);
return v___x_21_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00closureLoop_spec__0___boxed(lean_object* v_seen_22_, lean_object* v_init_23_, lean_object* v_x_24_, lean_object* v___y_25_){
_start:
{
lean_object* v_res_26_; 
v_res_26_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00closureLoop_spec__0(v_seen_22_, v_init_23_, v_x_24_);
lean_dec(v_seen_22_);
return v_res_26_;
}
}
LEAN_EXPORT lean_object* l_closureLoop(lean_object* v_env_28_, lean_object* v_stack_29_, lean_object* v_seen_30_){
_start:
{
lean_object* v___x_32_; lean_object* v___x_33_; uint8_t v___x_34_; 
v___x_32_ = lean_array_get_size(v_stack_29_);
v___x_33_ = lean_unsigned_to_nat(0u);
v___x_34_ = lean_nat_dec_eq(v___x_32_, v___x_33_);
if (v___x_34_ == 0)
{
lean_object* v___x_35_; lean_object* v___x_36_; lean_object* v___x_37_; lean_object* v_n_38_; lean_object* v_st_39_; uint8_t v___x_40_; 
v___x_35_ = lean_box(0);
v___x_36_ = lean_unsigned_to_nat(1u);
v___x_37_ = lean_nat_sub(v___x_32_, v___x_36_);
v_n_38_ = lean_array_get(v___x_35_, v_stack_29_, v___x_37_);
lean_dec(v___x_37_);
v_st_39_ = lean_array_pop(v_stack_29_);
v___x_40_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_NameMap_contains_spec__0___redArg(v_n_38_, v_seen_30_);
if (v___x_40_ == 0)
{
lean_object* v_seen_41_; lean_object* v___x_42_; 
lean_inc_n(v_n_38_, 2);
v_seen_41_ = l_Lean_NameSet_insert(v_seen_30_, v_n_38_);
lean_inc_ref(v_env_28_);
v___x_42_ = l_Lean_Environment_find_x3f(v_env_28_, v_n_38_, v___x_40_);
if (lean_obj_tag(v___x_42_) == 0)
{
lean_object* v___x_43_; uint8_t v___x_44_; lean_object* v___x_45_; lean_object* v___x_46_; lean_object* v___x_47_; lean_object* v___x_48_; 
lean_dec(v_seen_41_);
lean_dec_ref(v_st_39_);
lean_dec_ref(v_env_28_);
v___x_43_ = ((lean_object*)(l_closureLoop___closed__0));
v___x_44_ = 1;
v___x_45_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_n_38_, v___x_44_);
v___x_46_ = lean_string_append(v___x_43_, v___x_45_);
lean_dec_ref(v___x_45_);
v___x_47_ = lean_alloc_ctor(18, 1, 0);
lean_ctor_set(v___x_47_, 0, v___x_46_);
v___x_48_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_48_, 0, v___x_47_);
return v___x_48_;
}
else
{
lean_object* v_val_49_; lean_object* v___x_50_; lean_object* v___x_51_; 
lean_dec(v_n_38_);
v_val_49_ = lean_ctor_get(v___x_42_, 0);
lean_inc(v_val_49_);
lean_dec_ref_known(v___x_42_, 1);
v___x_50_ = l_Lean_ConstantInfo_getUsedConstantsAsSet(v_val_49_);
v___x_51_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00closureLoop_spec__0(v_seen_41_, v_st_39_, v___x_50_);
if (lean_obj_tag(v___x_51_) == 0)
{
lean_object* v_a_52_; lean_object* v_a_53_; 
v_a_52_ = lean_ctor_get(v___x_51_, 0);
lean_inc(v_a_52_);
lean_dec_ref_known(v___x_51_, 1);
v_a_53_ = lean_ctor_get(v_a_52_, 0);
lean_inc(v_a_53_);
lean_dec(v_a_52_);
v_stack_29_ = v_a_53_;
v_seen_30_ = v_seen_41_;
goto _start;
}
else
{
lean_object* v_a_55_; lean_object* v___x_57_; uint8_t v_isShared_58_; uint8_t v_isSharedCheck_62_; 
lean_dec(v_seen_41_);
lean_dec_ref(v_env_28_);
v_a_55_ = lean_ctor_get(v___x_51_, 0);
v_isSharedCheck_62_ = !lean_is_exclusive(v___x_51_);
if (v_isSharedCheck_62_ == 0)
{
v___x_57_ = v___x_51_;
v_isShared_58_ = v_isSharedCheck_62_;
goto v_resetjp_56_;
}
else
{
lean_inc(v_a_55_);
lean_dec(v___x_51_);
v___x_57_ = lean_box(0);
v_isShared_58_ = v_isSharedCheck_62_;
goto v_resetjp_56_;
}
v_resetjp_56_:
{
lean_object* v___x_60_; 
if (v_isShared_58_ == 0)
{
v___x_60_ = v___x_57_;
goto v_reusejp_59_;
}
else
{
lean_object* v_reuseFailAlloc_61_; 
v_reuseFailAlloc_61_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_61_, 0, v_a_55_);
v___x_60_ = v_reuseFailAlloc_61_;
goto v_reusejp_59_;
}
v_reusejp_59_:
{
return v___x_60_;
}
}
}
}
}
else
{
lean_dec(v_n_38_);
v_stack_29_ = v_st_39_;
goto _start;
}
}
else
{
lean_object* v___x_64_; 
lean_dec_ref(v_stack_29_);
lean_dec_ref(v_env_28_);
v___x_64_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_64_, 0, v_seen_30_);
return v___x_64_;
}
}
}
LEAN_EXPORT lean_object* l_closureLoop___boxed(lean_object* v_env_65_, lean_object* v_stack_66_, lean_object* v_seen_67_, lean_object* v_a_68_){
_start:
{
lean_object* v_res_69_; 
v_res_69_ = l_closureLoop(v_env_65_, v_stack_66_, v_seen_67_);
return v_res_69_;
}
}
LEAN_EXPORT lean_object* l_out(lean_object* v_s_70_){
_start:
{
lean_object* v___x_72_; 
v___x_72_ = l_IO_println___at___00__private_Lean_Shell_0__Lean_ShellOptions_process_spec__3(v_s_70_);
if (lean_obj_tag(v___x_72_) == 0)
{
lean_object* v___x_73_; lean_object* v_flush_74_; lean_object* v___x_75_; 
lean_dec_ref_known(v___x_72_, 1);
v___x_73_ = lean_get_stdout();
v_flush_74_ = lean_ctor_get(v___x_73_, 0);
lean_inc_ref(v_flush_74_);
lean_dec_ref(v___x_73_);
v___x_75_ = lean_apply_1(v_flush_74_, lean_box(0));
return v___x_75_;
}
else
{
return v___x_72_;
}
}
}
LEAN_EXPORT lean_object* l_out___boxed(lean_object* v_s_76_, lean_object* v_a_77_){
_start:
{
lean_object* v_res_78_; 
v_res_78_ = l_out(v_s_76_);
return v_res_78_;
}
}
LEAN_EXPORT lean_object* l_main___lam__0(){
_start:
{
lean_object* v___x_80_; lean_object* v___x_81_; 
v___x_80_ = lean_io_mono_ms_now();
v___x_81_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_81_, 0, v___x_80_);
return v___x_81_;
}
}
LEAN_EXPORT lean_object* l_main___lam__0___boxed(lean_object* v___y_82_){
_start:
{
lean_object* v_res_83_; 
v_res_83_ = l_main___lam__0();
return v_res_83_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00main_spec__0(size_t v_sz_84_, size_t v_i_85_, lean_object* v_bs_86_){
_start:
{
uint8_t v___x_87_; 
v___x_87_ = lean_usize_dec_lt(v_i_85_, v_sz_84_);
if (v___x_87_ == 0)
{
return v_bs_86_;
}
else
{
lean_object* v_v_88_; lean_object* v___x_89_; lean_object* v_bs_x27_90_; lean_object* v___x_91_; size_t v___x_92_; size_t v___x_93_; lean_object* v___x_94_; 
v_v_88_ = lean_array_uget(v_bs_86_, v_i_85_);
v___x_89_ = lean_unsigned_to_nat(0u);
v_bs_x27_90_ = lean_array_uset(v_bs_86_, v_i_85_, v___x_89_);
v___x_91_ = l_String_toName(v_v_88_);
v___x_92_ = ((size_t)1ULL);
v___x_93_ = lean_usize_add(v_i_85_, v___x_92_);
v___x_94_ = lean_array_uset(v_bs_x27_90_, v_i_85_, v___x_91_);
v_i_85_ = v___x_93_;
v_bs_86_ = v___x_94_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00main_spec__0___boxed(lean_object* v_sz_96_, lean_object* v_i_97_, lean_object* v_bs_98_){
_start:
{
size_t v_sz_boxed_99_; size_t v_i_boxed_100_; lean_object* v_res_101_; 
v_sz_boxed_99_ = lean_unbox_usize(v_sz_96_);
lean_dec(v_sz_96_);
v_i_boxed_100_ = lean_unbox_usize(v_i_97_);
lean_dec(v_i_97_);
v_res_101_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00main_spec__0(v_sz_boxed_99_, v_i_boxed_100_, v_bs_98_);
return v_res_101_;
}
}
static lean_object* _init_l_Std_DTreeMap_Internal_Impl_forInStep___at___00Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__12_spec__15___closed__17(void){
_start:
{
lean_object* v___x_121_; lean_object* v___x_122_; lean_object* v___x_123_; lean_object* v___x_124_; lean_object* v___x_125_; lean_object* v___x_126_; 
v___x_121_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_forInStep___at___00Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__12_spec__15___closed__16));
v___x_122_ = lean_unsigned_to_nat(14u);
v___x_123_ = lean_unsigned_to_nat(22u);
v___x_124_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_forInStep___at___00Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__12_spec__15___closed__15));
v___x_125_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_forInStep___at___00Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__12_spec__15___closed__14));
v___x_126_ = l_mkPanicMessageWithDecl(v___x_125_, v___x_124_, v___x_123_, v___x_122_, v___x_121_);
return v___x_126_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__12_spec__15(lean_object* v_a_127_, lean_object* v___x_128_, lean_object* v_init_129_, lean_object* v_x_130_){
_start:
{
if (lean_obj_tag(v_x_130_) == 0)
{
lean_object* v_k_132_; lean_object* v_l_133_; lean_object* v_r_134_; lean_object* v___y_136_; lean_object* v___y_137_; lean_object* v___y_138_; lean_object* v___y_139_; lean_object* v___y_162_; lean_object* v___y_163_; lean_object* v___y_164_; lean_object* v___y_165_; lean_object* v___y_184_; lean_object* v___y_185_; lean_object* v___y_186_; lean_object* v___y_187_; lean_object* v___y_188_; lean_object* v___y_189_; lean_object* v___y_201_; lean_object* v___y_202_; lean_object* v___y_203_; uint8_t v___y_204_; lean_object* v___y_205_; lean_object* v___y_206_; lean_object* v___y_207_; lean_object* v___y_223_; lean_object* v___y_224_; lean_object* v_nErdos_225_; lean_object* v_erdosMods_226_; lean_object* v___x_248_; uint8_t v___x_249_; lean_object* v___x_250_; 
v_k_132_ = lean_ctor_get(v_x_130_, 1);
lean_inc(v_k_132_);
v_l_133_ = lean_ctor_get(v_x_130_, 3);
lean_inc(v_l_133_);
v_r_134_ = lean_ctor_get(v_x_130_, 4);
lean_inc(v_r_134_);
lean_dec_ref_known(v_x_130_, 5);
v___x_248_ = lean_box(0);
v___x_249_ = 0;
lean_inc_ref(v_a_127_);
v___x_250_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__12_spec__15(v_a_127_, v___x_128_, v_init_129_, v_l_133_);
if (lean_obj_tag(v___x_250_) == 0)
{
lean_object* v_a_251_; lean_object* v_a_252_; lean_object* v_fst_253_; lean_object* v_snd_254_; lean_object* v___y_256_; lean_object* v___y_257_; lean_object* v___y_264_; lean_object* v___x_269_; 
v_a_251_ = lean_ctor_get(v___x_250_, 0);
lean_inc(v_a_251_);
lean_dec_ref_known(v___x_250_, 1);
v_a_252_ = lean_ctor_get(v_a_251_, 0);
lean_inc(v_a_252_);
lean_dec(v_a_251_);
v_fst_253_ = lean_ctor_get(v_a_252_, 0);
lean_inc(v_fst_253_);
v_snd_254_ = lean_ctor_get(v_a_252_, 1);
lean_inc(v_snd_254_);
lean_dec(v_a_252_);
lean_inc(v_k_132_);
lean_inc_ref(v_a_127_);
v___x_269_ = l_Lean_Environment_find_x3f(v_a_127_, v_k_132_, v___x_249_);
if (lean_obj_tag(v___x_269_) == 0)
{
lean_object* v___x_270_; lean_object* v___x_271_; 
v___x_270_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_forInStep___at___00Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__12_spec__15___closed__17, &l_Std_DTreeMap_Internal_Impl_forInStep___at___00Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__12_spec__15___closed__17_once, _init_l_Std_DTreeMap_Internal_Impl_forInStep___at___00Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__12_spec__15___closed__17);
v___x_271_ = l_panic___at___00__private_Lean_Compiler_LCNF_EmitC_0__Lean_Compiler_LCNF_emitMainFnIfNeeded_emitMainFn_spec__0(v___x_270_);
v___y_264_ = v___x_271_;
goto v___jp_263_;
}
else
{
lean_object* v_val_272_; 
v_val_272_ = lean_ctor_get(v___x_269_, 0);
lean_inc(v_val_272_);
lean_dec_ref_known(v___x_269_, 1);
v___y_264_ = v_val_272_;
goto v___jp_263_;
}
v___jp_255_:
{
lean_object* v___x_258_; uint8_t v___x_259_; 
v___x_258_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_forInStep___at___00Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__12_spec__15___closed__9));
v___x_259_ = l_Lean_Name_isPrefixOf(v___x_258_, v___y_257_);
if (v___x_259_ == 0)
{
v___y_223_ = v___y_256_;
v___y_224_ = v___y_257_;
v_nErdos_225_ = v_fst_253_;
v_erdosMods_226_ = v_snd_254_;
goto v___jp_222_;
}
else
{
lean_object* v___x_260_; lean_object* v___x_261_; lean_object* v___x_262_; 
v___x_260_ = lean_unsigned_to_nat(1u);
v___x_261_ = lean_nat_add(v_fst_253_, v___x_260_);
lean_dec(v_fst_253_);
lean_inc(v___y_257_);
v___x_262_ = l_Lean_NameSet_insert(v_snd_254_, v___y_257_);
v___y_223_ = v___y_256_;
v___y_224_ = v___y_257_;
v_nErdos_225_ = v___x_261_;
v_erdosMods_226_ = v___x_262_;
goto v___jp_222_;
}
}
v___jp_263_:
{
lean_object* v___x_265_; 
v___x_265_ = l_Lean_Environment_getModuleIdxFor_x3f(v_a_127_, v_k_132_);
if (lean_obj_tag(v___x_265_) == 0)
{
lean_object* v___x_266_; 
v___x_266_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_forInStep___at___00Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__12_spec__15___closed__13));
v___y_256_ = v___y_264_;
v___y_257_ = v___x_266_;
goto v___jp_255_;
}
else
{
lean_object* v_val_267_; lean_object* v___x_268_; 
v_val_267_ = lean_ctor_get(v___x_265_, 0);
lean_inc(v_val_267_);
lean_dec_ref_known(v___x_265_, 1);
v___x_268_ = lean_array_get_borrowed(v___x_248_, v___x_128_, v_val_267_);
lean_dec(v_val_267_);
lean_inc(v___x_268_);
v___y_256_ = v___y_264_;
v___y_257_ = v___x_268_;
goto v___jp_255_;
}
}
}
else
{
lean_dec(v_r_134_);
lean_dec(v_k_132_);
lean_dec_ref(v_a_127_);
return v___x_250_;
}
v___jp_135_:
{
uint8_t v___x_140_; 
v___x_140_ = l_Lean_ConstantInfo_isPartial(v___y_136_);
lean_dec_ref(v___y_136_);
if (v___x_140_ == 0)
{
lean_object* v___x_141_; 
lean_dec(v___y_138_);
lean_dec(v_k_132_);
v___x_141_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_141_, 0, v___y_137_);
lean_ctor_set(v___x_141_, 1, v___y_139_);
v_init_129_ = v___x_141_;
v_x_130_ = v_r_134_;
goto _start;
}
else
{
lean_object* v___x_143_; lean_object* v___x_144_; lean_object* v___x_145_; lean_object* v___x_146_; lean_object* v___x_147_; lean_object* v___x_148_; lean_object* v___x_149_; lean_object* v___x_150_; 
v___x_143_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_forInStep___at___00Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__12_spec__15___closed__0));
v___x_144_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_k_132_, v___x_140_);
v___x_145_ = lean_string_append(v___x_143_, v___x_144_);
lean_dec_ref(v___x_144_);
v___x_146_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_forInStep___at___00Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__12_spec__15___closed__1));
v___x_147_ = lean_string_append(v___x_145_, v___x_146_);
v___x_148_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___y_138_, v___x_140_);
v___x_149_ = lean_string_append(v___x_147_, v___x_148_);
lean_dec_ref(v___x_148_);
v___x_150_ = l_out(v___x_149_);
if (lean_obj_tag(v___x_150_) == 0)
{
lean_object* v___x_151_; 
lean_dec_ref_known(v___x_150_, 1);
v___x_151_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_151_, 0, v___y_137_);
lean_ctor_set(v___x_151_, 1, v___y_139_);
v_init_129_ = v___x_151_;
v_x_130_ = v_r_134_;
goto _start;
}
else
{
lean_object* v_a_153_; lean_object* v___x_155_; uint8_t v_isShared_156_; uint8_t v_isSharedCheck_160_; 
lean_dec(v___y_139_);
lean_dec(v___y_137_);
lean_dec(v_r_134_);
lean_dec_ref(v_a_127_);
v_a_153_ = lean_ctor_get(v___x_150_, 0);
v_isSharedCheck_160_ = !lean_is_exclusive(v___x_150_);
if (v_isSharedCheck_160_ == 0)
{
v___x_155_ = v___x_150_;
v_isShared_156_ = v_isSharedCheck_160_;
goto v_resetjp_154_;
}
else
{
lean_inc(v_a_153_);
lean_dec(v___x_150_);
v___x_155_ = lean_box(0);
v_isShared_156_ = v_isSharedCheck_160_;
goto v_resetjp_154_;
}
v_resetjp_154_:
{
lean_object* v___x_158_; 
if (v_isShared_156_ == 0)
{
v___x_158_ = v___x_155_;
goto v_reusejp_157_;
}
else
{
lean_object* v_reuseFailAlloc_159_; 
v_reuseFailAlloc_159_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_159_, 0, v_a_153_);
v___x_158_ = v_reuseFailAlloc_159_;
goto v_reusejp_157_;
}
v_reusejp_157_:
{
return v___x_158_;
}
}
}
}
}
v___jp_161_:
{
uint8_t v___x_166_; 
v___x_166_ = l_Lean_ConstantInfo_isUnsafe(v___y_162_);
if (v___x_166_ == 0)
{
v___y_136_ = v___y_162_;
v___y_137_ = v___y_163_;
v___y_138_ = v___y_164_;
v___y_139_ = v___y_165_;
goto v___jp_135_;
}
else
{
lean_object* v___x_167_; lean_object* v___x_168_; lean_object* v___x_169_; lean_object* v___x_170_; lean_object* v___x_171_; lean_object* v___x_172_; lean_object* v___x_173_; lean_object* v___x_174_; 
v___x_167_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_forInStep___at___00Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__12_spec__15___closed__2));
lean_inc(v_k_132_);
v___x_168_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_k_132_, v___x_166_);
v___x_169_ = lean_string_append(v___x_167_, v___x_168_);
lean_dec_ref(v___x_168_);
v___x_170_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_forInStep___at___00Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__12_spec__15___closed__1));
v___x_171_ = lean_string_append(v___x_169_, v___x_170_);
lean_inc(v___y_164_);
v___x_172_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___y_164_, v___x_166_);
v___x_173_ = lean_string_append(v___x_171_, v___x_172_);
lean_dec_ref(v___x_172_);
v___x_174_ = l_out(v___x_173_);
if (lean_obj_tag(v___x_174_) == 0)
{
lean_dec_ref_known(v___x_174_, 1);
v___y_136_ = v___y_162_;
v___y_137_ = v___y_163_;
v___y_138_ = v___y_164_;
v___y_139_ = v___y_165_;
goto v___jp_135_;
}
else
{
lean_object* v_a_175_; lean_object* v___x_177_; uint8_t v_isShared_178_; uint8_t v_isSharedCheck_182_; 
lean_dec(v___y_165_);
lean_dec(v___y_164_);
lean_dec(v___y_163_);
lean_dec_ref(v___y_162_);
lean_dec(v_r_134_);
lean_dec(v_k_132_);
lean_dec_ref(v_a_127_);
v_a_175_ = lean_ctor_get(v___x_174_, 0);
v_isSharedCheck_182_ = !lean_is_exclusive(v___x_174_);
if (v_isSharedCheck_182_ == 0)
{
v___x_177_ = v___x_174_;
v_isShared_178_ = v_isSharedCheck_182_;
goto v_resetjp_176_;
}
else
{
lean_inc(v_a_175_);
lean_dec(v___x_174_);
v___x_177_ = lean_box(0);
v_isShared_178_ = v_isSharedCheck_182_;
goto v_resetjp_176_;
}
v_resetjp_176_:
{
lean_object* v___x_180_; 
if (v_isShared_178_ == 0)
{
v___x_180_ = v___x_177_;
goto v_reusejp_179_;
}
else
{
lean_object* v_reuseFailAlloc_181_; 
v_reuseFailAlloc_181_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_181_, 0, v_a_175_);
v___x_180_ = v_reuseFailAlloc_181_;
goto v_reusejp_179_;
}
v_reusejp_179_:
{
return v___x_180_;
}
}
}
}
}
v___jp_183_:
{
lean_object* v___x_190_; lean_object* v___x_191_; 
v___x_190_ = lean_string_append(v___y_187_, v___y_189_);
v___x_191_ = l_out(v___x_190_);
if (lean_obj_tag(v___x_191_) == 0)
{
lean_dec_ref_known(v___x_191_, 1);
v___y_162_ = v___y_184_;
v___y_163_ = v___y_185_;
v___y_164_ = v___y_186_;
v___y_165_ = v___y_188_;
goto v___jp_161_;
}
else
{
lean_object* v_a_192_; lean_object* v___x_194_; uint8_t v_isShared_195_; uint8_t v_isSharedCheck_199_; 
lean_dec(v___y_188_);
lean_dec(v___y_186_);
lean_dec(v___y_185_);
lean_dec_ref(v___y_184_);
lean_dec(v_r_134_);
lean_dec(v_k_132_);
lean_dec_ref(v_a_127_);
v_a_192_ = lean_ctor_get(v___x_191_, 0);
v_isSharedCheck_199_ = !lean_is_exclusive(v___x_191_);
if (v_isSharedCheck_199_ == 0)
{
v___x_194_ = v___x_191_;
v_isShared_195_ = v_isSharedCheck_199_;
goto v_resetjp_193_;
}
else
{
lean_inc(v_a_192_);
lean_dec(v___x_191_);
v___x_194_ = lean_box(0);
v_isShared_195_ = v_isSharedCheck_199_;
goto v_resetjp_193_;
}
v_resetjp_193_:
{
lean_object* v___x_197_; 
if (v_isShared_195_ == 0)
{
v___x_197_ = v___x_194_;
goto v_reusejp_196_;
}
else
{
lean_object* v_reuseFailAlloc_198_; 
v_reuseFailAlloc_198_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_198_, 0, v_a_192_);
v___x_197_ = v_reuseFailAlloc_198_;
goto v_reusejp_196_;
}
v_reusejp_196_:
{
return v___x_197_;
}
}
}
}
v___jp_200_:
{
lean_object* v___x_208_; lean_object* v___x_209_; lean_object* v___x_210_; lean_object* v___x_211_; lean_object* v___x_212_; lean_object* v___x_213_; 
v___x_208_ = lean_string_append(v___y_206_, v___y_207_);
v___x_209_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_forInStep___at___00Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__12_spec__15___closed__3));
v___x_210_ = lean_string_append(v___x_208_, v___x_209_);
lean_inc(v___y_203_);
v___x_211_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___y_203_, v___y_204_);
v___x_212_ = lean_string_append(v___x_210_, v___x_211_);
lean_dec_ref(v___x_211_);
v___x_213_ = l_out(v___x_212_);
if (lean_obj_tag(v___x_213_) == 0)
{
lean_dec_ref_known(v___x_213_, 1);
v___y_162_ = v___y_201_;
v___y_163_ = v___y_202_;
v___y_164_ = v___y_203_;
v___y_165_ = v___y_205_;
goto v___jp_161_;
}
else
{
lean_object* v_a_214_; lean_object* v___x_216_; uint8_t v_isShared_217_; uint8_t v_isSharedCheck_221_; 
lean_dec(v___y_205_);
lean_dec(v___y_203_);
lean_dec(v___y_202_);
lean_dec_ref(v___y_201_);
lean_dec(v_r_134_);
lean_dec(v_k_132_);
lean_dec_ref(v_a_127_);
v_a_214_ = lean_ctor_get(v___x_213_, 0);
v_isSharedCheck_221_ = !lean_is_exclusive(v___x_213_);
if (v_isSharedCheck_221_ == 0)
{
v___x_216_ = v___x_213_;
v_isShared_217_ = v_isSharedCheck_221_;
goto v_resetjp_215_;
}
else
{
lean_inc(v_a_214_);
lean_dec(v___x_213_);
v___x_216_ = lean_box(0);
v_isShared_217_ = v_isSharedCheck_221_;
goto v_resetjp_215_;
}
v_resetjp_215_:
{
lean_object* v___x_219_; 
if (v_isShared_217_ == 0)
{
v___x_219_ = v___x_216_;
goto v_reusejp_218_;
}
else
{
lean_object* v_reuseFailAlloc_220_; 
v_reuseFailAlloc_220_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_220_, 0, v_a_214_);
v___x_219_ = v_reuseFailAlloc_220_;
goto v_reusejp_218_;
}
v_reusejp_218_:
{
return v___x_219_;
}
}
}
}
v___jp_222_:
{
switch(lean_obj_tag(v___y_223_))
{
case 0:
{
lean_object* v_val_227_; uint8_t v_isUnsafe_228_; lean_object* v___x_229_; uint8_t v___x_230_; lean_object* v___x_231_; lean_object* v___x_232_; lean_object* v___x_233_; lean_object* v___x_234_; 
v_val_227_ = lean_ctor_get(v___y_223_, 0);
v_isUnsafe_228_ = lean_ctor_get_uint8(v_val_227_, sizeof(void*)*1);
v___x_229_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_forInStep___at___00Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__12_spec__15___closed__5));
v___x_230_ = 1;
lean_inc(v_k_132_);
v___x_231_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_k_132_, v___x_230_);
v___x_232_ = lean_string_append(v___x_229_, v___x_231_);
lean_dec_ref(v___x_231_);
v___x_233_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_forInStep___at___00Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__12_spec__15___closed__6));
v___x_234_ = lean_string_append(v___x_232_, v___x_233_);
if (v_isUnsafe_228_ == 0)
{
lean_object* v___x_235_; 
v___x_235_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_forInStep___at___00Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__12_spec__15___closed__7));
v___y_201_ = v___y_223_;
v___y_202_ = v_nErdos_225_;
v___y_203_ = v___y_224_;
v___y_204_ = v___x_230_;
v___y_205_ = v_erdosMods_226_;
v___y_206_ = v___x_234_;
v___y_207_ = v___x_235_;
goto v___jp_200_;
}
else
{
lean_object* v___x_236_; 
v___x_236_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_forInStep___at___00Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__12_spec__15___closed__8));
v___y_201_ = v___y_223_;
v___y_202_ = v_nErdos_225_;
v___y_203_ = v___y_224_;
v___y_204_ = v___x_230_;
v___y_205_ = v_erdosMods_226_;
v___y_206_ = v___x_234_;
v___y_207_ = v___x_236_;
goto v___jp_200_;
}
}
case 3:
{
lean_object* v_val_237_; lean_object* v___x_238_; uint8_t v___x_239_; 
v_val_237_ = lean_ctor_get(v___y_223_, 0);
v___x_238_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_forInStep___at___00Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__12_spec__15___closed__9));
v___x_239_ = l_Lean_Name_isPrefixOf(v___x_238_, v___y_224_);
if (v___x_239_ == 0)
{
v___y_162_ = v___y_223_;
v___y_163_ = v_nErdos_225_;
v___y_164_ = v___y_224_;
v___y_165_ = v_erdosMods_226_;
goto v___jp_161_;
}
else
{
uint8_t v_isUnsafe_240_; lean_object* v___x_241_; lean_object* v___x_242_; lean_object* v___x_243_; lean_object* v___x_244_; lean_object* v___x_245_; 
v_isUnsafe_240_ = lean_ctor_get_uint8(v_val_237_, sizeof(void*)*3);
v___x_241_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_forInStep___at___00Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__12_spec__15___closed__10));
lean_inc(v_k_132_);
v___x_242_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_k_132_, v___x_239_);
v___x_243_ = lean_string_append(v___x_241_, v___x_242_);
lean_dec_ref(v___x_242_);
v___x_244_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_forInStep___at___00Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__12_spec__15___closed__11));
v___x_245_ = lean_string_append(v___x_243_, v___x_244_);
if (v_isUnsafe_240_ == 0)
{
lean_object* v___x_246_; 
v___x_246_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_forInStep___at___00Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__12_spec__15___closed__7));
v___y_184_ = v___y_223_;
v___y_185_ = v_nErdos_225_;
v___y_186_ = v___y_224_;
v___y_187_ = v___x_245_;
v___y_188_ = v_erdosMods_226_;
v___y_189_ = v___x_246_;
goto v___jp_183_;
}
else
{
lean_object* v___x_247_; 
v___x_247_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_forInStep___at___00Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__12_spec__15___closed__8));
v___y_184_ = v___y_223_;
v___y_185_ = v_nErdos_225_;
v___y_186_ = v___y_224_;
v___y_187_ = v___x_245_;
v___y_188_ = v_erdosMods_226_;
v___y_189_ = v___x_247_;
goto v___jp_183_;
}
}
}
default: 
{
v___y_162_ = v___y_223_;
v___y_163_ = v_nErdos_225_;
v___y_164_ = v___y_224_;
v___y_165_ = v_erdosMods_226_;
goto v___jp_161_;
}
}
}
}
else
{
lean_object* v___x_273_; lean_object* v___x_274_; 
lean_dec_ref(v_a_127_);
v___x_273_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_273_, 0, v_init_129_);
v___x_274_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_274_, 0, v___x_273_);
return v___x_274_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__12_spec__15___boxed(lean_object* v_a_275_, lean_object* v___x_276_, lean_object* v_init_277_, lean_object* v_x_278_, lean_object* v___y_279_){
_start:
{
lean_object* v_res_280_; 
v_res_280_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__12_spec__15(v_a_275_, v___x_276_, v_init_277_, v_x_278_);
lean_dec_ref(v___x_276_);
return v_res_280_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__12(lean_object* v_a_281_, lean_object* v___x_282_, lean_object* v_init_283_, lean_object* v_x_284_){
_start:
{
if (lean_obj_tag(v_x_284_) == 0)
{
lean_object* v_k_286_; lean_object* v_l_287_; lean_object* v_r_288_; lean_object* v___y_290_; lean_object* v___y_291_; lean_object* v___y_292_; lean_object* v___y_293_; lean_object* v___y_316_; lean_object* v___y_317_; lean_object* v___y_318_; lean_object* v___y_319_; lean_object* v___y_338_; lean_object* v___y_339_; lean_object* v___y_340_; lean_object* v___y_341_; lean_object* v___y_342_; lean_object* v___y_343_; lean_object* v___y_355_; lean_object* v___y_356_; lean_object* v___y_357_; lean_object* v___y_358_; lean_object* v___y_359_; uint8_t v___y_360_; lean_object* v___y_361_; lean_object* v___x_376_; lean_object* v___y_378_; lean_object* v___y_379_; lean_object* v_nErdos_380_; lean_object* v_erdosMods_381_; uint8_t v___x_403_; lean_object* v___x_404_; 
v_k_286_ = lean_ctor_get(v_x_284_, 1);
lean_inc(v_k_286_);
v_l_287_ = lean_ctor_get(v_x_284_, 3);
lean_inc(v_l_287_);
v_r_288_ = lean_ctor_get(v_x_284_, 4);
lean_inc(v_r_288_);
lean_dec_ref_known(v_x_284_, 5);
v___x_376_ = lean_box(0);
v___x_403_ = 0;
lean_inc_ref(v_a_281_);
v___x_404_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__12_spec__15(v_a_281_, v___x_282_, v_init_283_, v_l_287_);
if (lean_obj_tag(v___x_404_) == 0)
{
lean_object* v_a_405_; lean_object* v_a_406_; lean_object* v_fst_407_; lean_object* v_snd_408_; lean_object* v___y_410_; lean_object* v___y_411_; lean_object* v___y_418_; lean_object* v___x_423_; 
v_a_405_ = lean_ctor_get(v___x_404_, 0);
lean_inc(v_a_405_);
lean_dec_ref_known(v___x_404_, 1);
v_a_406_ = lean_ctor_get(v_a_405_, 0);
lean_inc(v_a_406_);
lean_dec(v_a_405_);
v_fst_407_ = lean_ctor_get(v_a_406_, 0);
lean_inc(v_fst_407_);
v_snd_408_ = lean_ctor_get(v_a_406_, 1);
lean_inc(v_snd_408_);
lean_dec(v_a_406_);
lean_inc(v_k_286_);
lean_inc_ref(v_a_281_);
v___x_423_ = l_Lean_Environment_find_x3f(v_a_281_, v_k_286_, v___x_403_);
if (lean_obj_tag(v___x_423_) == 0)
{
lean_object* v___x_424_; lean_object* v___x_425_; 
v___x_424_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_forInStep___at___00Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__12_spec__15___closed__17, &l_Std_DTreeMap_Internal_Impl_forInStep___at___00Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__12_spec__15___closed__17_once, _init_l_Std_DTreeMap_Internal_Impl_forInStep___at___00Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__12_spec__15___closed__17);
v___x_425_ = l_panic___at___00__private_Lean_Compiler_LCNF_EmitC_0__Lean_Compiler_LCNF_emitMainFnIfNeeded_emitMainFn_spec__0(v___x_424_);
v___y_418_ = v___x_425_;
goto v___jp_417_;
}
else
{
lean_object* v_val_426_; 
v_val_426_ = lean_ctor_get(v___x_423_, 0);
lean_inc(v_val_426_);
lean_dec_ref_known(v___x_423_, 1);
v___y_418_ = v_val_426_;
goto v___jp_417_;
}
v___jp_409_:
{
lean_object* v___x_412_; uint8_t v___x_413_; 
v___x_412_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_forInStep___at___00Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__12_spec__15___closed__9));
v___x_413_ = l_Lean_Name_isPrefixOf(v___x_412_, v___y_411_);
if (v___x_413_ == 0)
{
v___y_378_ = v___y_411_;
v___y_379_ = v___y_410_;
v_nErdos_380_ = v_fst_407_;
v_erdosMods_381_ = v_snd_408_;
goto v___jp_377_;
}
else
{
lean_object* v___x_414_; lean_object* v___x_415_; lean_object* v___x_416_; 
v___x_414_ = lean_unsigned_to_nat(1u);
v___x_415_ = lean_nat_add(v_fst_407_, v___x_414_);
lean_dec(v_fst_407_);
lean_inc(v___y_411_);
v___x_416_ = l_Lean_NameSet_insert(v_snd_408_, v___y_411_);
v___y_378_ = v___y_411_;
v___y_379_ = v___y_410_;
v_nErdos_380_ = v___x_415_;
v_erdosMods_381_ = v___x_416_;
goto v___jp_377_;
}
}
v___jp_417_:
{
lean_object* v___x_419_; 
v___x_419_ = l_Lean_Environment_getModuleIdxFor_x3f(v_a_281_, v_k_286_);
if (lean_obj_tag(v___x_419_) == 0)
{
lean_object* v___x_420_; 
v___x_420_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_forInStep___at___00Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__12_spec__15___closed__13));
v___y_410_ = v___y_418_;
v___y_411_ = v___x_420_;
goto v___jp_409_;
}
else
{
lean_object* v_val_421_; lean_object* v___x_422_; 
v_val_421_ = lean_ctor_get(v___x_419_, 0);
lean_inc(v_val_421_);
lean_dec_ref_known(v___x_419_, 1);
v___x_422_ = lean_array_get_borrowed(v___x_376_, v___x_282_, v_val_421_);
lean_dec(v_val_421_);
lean_inc(v___x_422_);
v___y_410_ = v___y_418_;
v___y_411_ = v___x_422_;
goto v___jp_409_;
}
}
}
else
{
lean_dec(v_r_288_);
lean_dec(v_k_286_);
lean_dec_ref(v_a_281_);
return v___x_404_;
}
v___jp_289_:
{
uint8_t v___x_294_; 
v___x_294_ = l_Lean_ConstantInfo_isPartial(v___y_293_);
lean_dec_ref(v___y_293_);
if (v___x_294_ == 0)
{
lean_object* v___x_295_; lean_object* v___x_296_; 
lean_dec(v___y_291_);
lean_dec(v_k_286_);
v___x_295_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_295_, 0, v___y_290_);
lean_ctor_set(v___x_295_, 1, v___y_292_);
v___x_296_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__12_spec__15(v_a_281_, v___x_282_, v___x_295_, v_r_288_);
return v___x_296_;
}
else
{
lean_object* v___x_297_; lean_object* v___x_298_; lean_object* v___x_299_; lean_object* v___x_300_; lean_object* v___x_301_; lean_object* v___x_302_; lean_object* v___x_303_; lean_object* v___x_304_; 
v___x_297_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_forInStep___at___00Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__12_spec__15___closed__0));
v___x_298_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_k_286_, v___x_294_);
v___x_299_ = lean_string_append(v___x_297_, v___x_298_);
lean_dec_ref(v___x_298_);
v___x_300_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_forInStep___at___00Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__12_spec__15___closed__1));
v___x_301_ = lean_string_append(v___x_299_, v___x_300_);
v___x_302_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___y_291_, v___x_294_);
v___x_303_ = lean_string_append(v___x_301_, v___x_302_);
lean_dec_ref(v___x_302_);
v___x_304_ = l_out(v___x_303_);
if (lean_obj_tag(v___x_304_) == 0)
{
lean_object* v___x_305_; lean_object* v___x_306_; 
lean_dec_ref_known(v___x_304_, 1);
v___x_305_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_305_, 0, v___y_290_);
lean_ctor_set(v___x_305_, 1, v___y_292_);
v___x_306_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__12_spec__15(v_a_281_, v___x_282_, v___x_305_, v_r_288_);
return v___x_306_;
}
else
{
lean_object* v_a_307_; lean_object* v___x_309_; uint8_t v_isShared_310_; uint8_t v_isSharedCheck_314_; 
lean_dec(v___y_292_);
lean_dec(v___y_290_);
lean_dec(v_r_288_);
lean_dec_ref(v_a_281_);
v_a_307_ = lean_ctor_get(v___x_304_, 0);
v_isSharedCheck_314_ = !lean_is_exclusive(v___x_304_);
if (v_isSharedCheck_314_ == 0)
{
v___x_309_ = v___x_304_;
v_isShared_310_ = v_isSharedCheck_314_;
goto v_resetjp_308_;
}
else
{
lean_inc(v_a_307_);
lean_dec(v___x_304_);
v___x_309_ = lean_box(0);
v_isShared_310_ = v_isSharedCheck_314_;
goto v_resetjp_308_;
}
v_resetjp_308_:
{
lean_object* v___x_312_; 
if (v_isShared_310_ == 0)
{
v___x_312_ = v___x_309_;
goto v_reusejp_311_;
}
else
{
lean_object* v_reuseFailAlloc_313_; 
v_reuseFailAlloc_313_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_313_, 0, v_a_307_);
v___x_312_ = v_reuseFailAlloc_313_;
goto v_reusejp_311_;
}
v_reusejp_311_:
{
return v___x_312_;
}
}
}
}
}
v___jp_315_:
{
uint8_t v___x_320_; 
v___x_320_ = l_Lean_ConstantInfo_isUnsafe(v___y_319_);
if (v___x_320_ == 0)
{
v___y_290_ = v___y_316_;
v___y_291_ = v___y_318_;
v___y_292_ = v___y_317_;
v___y_293_ = v___y_319_;
goto v___jp_289_;
}
else
{
lean_object* v___x_321_; lean_object* v___x_322_; lean_object* v___x_323_; lean_object* v___x_324_; lean_object* v___x_325_; lean_object* v___x_326_; lean_object* v___x_327_; lean_object* v___x_328_; 
v___x_321_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_forInStep___at___00Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__12_spec__15___closed__2));
lean_inc(v_k_286_);
v___x_322_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_k_286_, v___x_320_);
v___x_323_ = lean_string_append(v___x_321_, v___x_322_);
lean_dec_ref(v___x_322_);
v___x_324_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_forInStep___at___00Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__12_spec__15___closed__1));
v___x_325_ = lean_string_append(v___x_323_, v___x_324_);
lean_inc(v___y_318_);
v___x_326_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___y_318_, v___x_320_);
v___x_327_ = lean_string_append(v___x_325_, v___x_326_);
lean_dec_ref(v___x_326_);
v___x_328_ = l_out(v___x_327_);
if (lean_obj_tag(v___x_328_) == 0)
{
lean_dec_ref_known(v___x_328_, 1);
v___y_290_ = v___y_316_;
v___y_291_ = v___y_318_;
v___y_292_ = v___y_317_;
v___y_293_ = v___y_319_;
goto v___jp_289_;
}
else
{
lean_object* v_a_329_; lean_object* v___x_331_; uint8_t v_isShared_332_; uint8_t v_isSharedCheck_336_; 
lean_dec_ref(v___y_319_);
lean_dec(v___y_318_);
lean_dec(v___y_317_);
lean_dec(v___y_316_);
lean_dec(v_r_288_);
lean_dec(v_k_286_);
lean_dec_ref(v_a_281_);
v_a_329_ = lean_ctor_get(v___x_328_, 0);
v_isSharedCheck_336_ = !lean_is_exclusive(v___x_328_);
if (v_isSharedCheck_336_ == 0)
{
v___x_331_ = v___x_328_;
v_isShared_332_ = v_isSharedCheck_336_;
goto v_resetjp_330_;
}
else
{
lean_inc(v_a_329_);
lean_dec(v___x_328_);
v___x_331_ = lean_box(0);
v_isShared_332_ = v_isSharedCheck_336_;
goto v_resetjp_330_;
}
v_resetjp_330_:
{
lean_object* v___x_334_; 
if (v_isShared_332_ == 0)
{
v___x_334_ = v___x_331_;
goto v_reusejp_333_;
}
else
{
lean_object* v_reuseFailAlloc_335_; 
v_reuseFailAlloc_335_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_335_, 0, v_a_329_);
v___x_334_ = v_reuseFailAlloc_335_;
goto v_reusejp_333_;
}
v_reusejp_333_:
{
return v___x_334_;
}
}
}
}
}
v___jp_337_:
{
lean_object* v___x_344_; lean_object* v___x_345_; 
v___x_344_ = lean_string_append(v___y_339_, v___y_343_);
v___x_345_ = l_out(v___x_344_);
if (lean_obj_tag(v___x_345_) == 0)
{
lean_dec_ref_known(v___x_345_, 1);
v___y_316_ = v___y_338_;
v___y_317_ = v___y_341_;
v___y_318_ = v___y_340_;
v___y_319_ = v___y_342_;
goto v___jp_315_;
}
else
{
lean_object* v_a_346_; lean_object* v___x_348_; uint8_t v_isShared_349_; uint8_t v_isSharedCheck_353_; 
lean_dec_ref(v___y_342_);
lean_dec(v___y_341_);
lean_dec(v___y_340_);
lean_dec(v___y_338_);
lean_dec(v_r_288_);
lean_dec(v_k_286_);
lean_dec_ref(v_a_281_);
v_a_346_ = lean_ctor_get(v___x_345_, 0);
v_isSharedCheck_353_ = !lean_is_exclusive(v___x_345_);
if (v_isSharedCheck_353_ == 0)
{
v___x_348_ = v___x_345_;
v_isShared_349_ = v_isSharedCheck_353_;
goto v_resetjp_347_;
}
else
{
lean_inc(v_a_346_);
lean_dec(v___x_345_);
v___x_348_ = lean_box(0);
v_isShared_349_ = v_isSharedCheck_353_;
goto v_resetjp_347_;
}
v_resetjp_347_:
{
lean_object* v___x_351_; 
if (v_isShared_349_ == 0)
{
v___x_351_ = v___x_348_;
goto v_reusejp_350_;
}
else
{
lean_object* v_reuseFailAlloc_352_; 
v_reuseFailAlloc_352_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_352_, 0, v_a_346_);
v___x_351_ = v_reuseFailAlloc_352_;
goto v_reusejp_350_;
}
v_reusejp_350_:
{
return v___x_351_;
}
}
}
}
v___jp_354_:
{
lean_object* v___x_362_; lean_object* v___x_363_; lean_object* v___x_364_; lean_object* v___x_365_; lean_object* v___x_366_; lean_object* v___x_367_; 
v___x_362_ = lean_string_append(v___y_359_, v___y_361_);
v___x_363_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_forInStep___at___00Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__12_spec__15___closed__3));
v___x_364_ = lean_string_append(v___x_362_, v___x_363_);
lean_inc(v___y_357_);
v___x_365_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___y_357_, v___y_360_);
v___x_366_ = lean_string_append(v___x_364_, v___x_365_);
lean_dec_ref(v___x_365_);
v___x_367_ = l_out(v___x_366_);
if (lean_obj_tag(v___x_367_) == 0)
{
lean_dec_ref_known(v___x_367_, 1);
v___y_316_ = v___y_355_;
v___y_317_ = v___y_356_;
v___y_318_ = v___y_357_;
v___y_319_ = v___y_358_;
goto v___jp_315_;
}
else
{
lean_object* v_a_368_; lean_object* v___x_370_; uint8_t v_isShared_371_; uint8_t v_isSharedCheck_375_; 
lean_dec_ref(v___y_358_);
lean_dec(v___y_357_);
lean_dec(v___y_356_);
lean_dec(v___y_355_);
lean_dec(v_r_288_);
lean_dec(v_k_286_);
lean_dec_ref(v_a_281_);
v_a_368_ = lean_ctor_get(v___x_367_, 0);
v_isSharedCheck_375_ = !lean_is_exclusive(v___x_367_);
if (v_isSharedCheck_375_ == 0)
{
v___x_370_ = v___x_367_;
v_isShared_371_ = v_isSharedCheck_375_;
goto v_resetjp_369_;
}
else
{
lean_inc(v_a_368_);
lean_dec(v___x_367_);
v___x_370_ = lean_box(0);
v_isShared_371_ = v_isSharedCheck_375_;
goto v_resetjp_369_;
}
v_resetjp_369_:
{
lean_object* v___x_373_; 
if (v_isShared_371_ == 0)
{
v___x_373_ = v___x_370_;
goto v_reusejp_372_;
}
else
{
lean_object* v_reuseFailAlloc_374_; 
v_reuseFailAlloc_374_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_374_, 0, v_a_368_);
v___x_373_ = v_reuseFailAlloc_374_;
goto v_reusejp_372_;
}
v_reusejp_372_:
{
return v___x_373_;
}
}
}
}
v___jp_377_:
{
switch(lean_obj_tag(v___y_379_))
{
case 0:
{
lean_object* v_val_382_; uint8_t v_isUnsafe_383_; lean_object* v___x_384_; uint8_t v___x_385_; lean_object* v___x_386_; lean_object* v___x_387_; lean_object* v___x_388_; lean_object* v___x_389_; 
v_val_382_ = lean_ctor_get(v___y_379_, 0);
v_isUnsafe_383_ = lean_ctor_get_uint8(v_val_382_, sizeof(void*)*1);
v___x_384_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_forInStep___at___00Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__12_spec__15___closed__5));
v___x_385_ = 1;
lean_inc(v_k_286_);
v___x_386_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_k_286_, v___x_385_);
v___x_387_ = lean_string_append(v___x_384_, v___x_386_);
lean_dec_ref(v___x_386_);
v___x_388_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_forInStep___at___00Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__12_spec__15___closed__6));
v___x_389_ = lean_string_append(v___x_387_, v___x_388_);
if (v_isUnsafe_383_ == 0)
{
lean_object* v___x_390_; 
v___x_390_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_forInStep___at___00Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__12_spec__15___closed__7));
v___y_355_ = v_nErdos_380_;
v___y_356_ = v_erdosMods_381_;
v___y_357_ = v___y_378_;
v___y_358_ = v___y_379_;
v___y_359_ = v___x_389_;
v___y_360_ = v___x_385_;
v___y_361_ = v___x_390_;
goto v___jp_354_;
}
else
{
lean_object* v___x_391_; 
v___x_391_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_forInStep___at___00Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__12_spec__15___closed__8));
v___y_355_ = v_nErdos_380_;
v___y_356_ = v_erdosMods_381_;
v___y_357_ = v___y_378_;
v___y_358_ = v___y_379_;
v___y_359_ = v___x_389_;
v___y_360_ = v___x_385_;
v___y_361_ = v___x_391_;
goto v___jp_354_;
}
}
case 3:
{
lean_object* v_val_392_; lean_object* v___x_393_; uint8_t v___x_394_; 
v_val_392_ = lean_ctor_get(v___y_379_, 0);
v___x_393_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_forInStep___at___00Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__12_spec__15___closed__9));
v___x_394_ = l_Lean_Name_isPrefixOf(v___x_393_, v___y_378_);
if (v___x_394_ == 0)
{
v___y_316_ = v_nErdos_380_;
v___y_317_ = v_erdosMods_381_;
v___y_318_ = v___y_378_;
v___y_319_ = v___y_379_;
goto v___jp_315_;
}
else
{
uint8_t v_isUnsafe_395_; lean_object* v___x_396_; lean_object* v___x_397_; lean_object* v___x_398_; lean_object* v___x_399_; lean_object* v___x_400_; 
v_isUnsafe_395_ = lean_ctor_get_uint8(v_val_392_, sizeof(void*)*3);
v___x_396_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_forInStep___at___00Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__12_spec__15___closed__10));
lean_inc(v_k_286_);
v___x_397_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_k_286_, v___x_394_);
v___x_398_ = lean_string_append(v___x_396_, v___x_397_);
lean_dec_ref(v___x_397_);
v___x_399_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_forInStep___at___00Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__12_spec__15___closed__11));
v___x_400_ = lean_string_append(v___x_398_, v___x_399_);
if (v_isUnsafe_395_ == 0)
{
lean_object* v___x_401_; 
v___x_401_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_forInStep___at___00Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__12_spec__15___closed__7));
v___y_338_ = v_nErdos_380_;
v___y_339_ = v___x_400_;
v___y_340_ = v___y_378_;
v___y_341_ = v_erdosMods_381_;
v___y_342_ = v___y_379_;
v___y_343_ = v___x_401_;
goto v___jp_337_;
}
else
{
lean_object* v___x_402_; 
v___x_402_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_forInStep___at___00Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__12_spec__15___closed__8));
v___y_338_ = v_nErdos_380_;
v___y_339_ = v___x_400_;
v___y_340_ = v___y_378_;
v___y_341_ = v_erdosMods_381_;
v___y_342_ = v___y_379_;
v___y_343_ = v___x_402_;
goto v___jp_337_;
}
}
}
default: 
{
v___y_316_ = v_nErdos_380_;
v___y_317_ = v_erdosMods_381_;
v___y_318_ = v___y_378_;
v___y_319_ = v___y_379_;
goto v___jp_315_;
}
}
}
}
else
{
lean_object* v___x_427_; lean_object* v___x_428_; 
lean_dec_ref(v_a_281_);
v___x_427_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_427_, 0, v_init_283_);
v___x_428_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_428_, 0, v___x_427_);
return v___x_428_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__12___boxed(lean_object* v_a_429_, lean_object* v___x_430_, lean_object* v_init_431_, lean_object* v_x_432_, lean_object* v___y_433_){
_start:
{
lean_object* v_res_434_; 
v_res_434_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__12(v_a_429_, v___x_430_, v_init_431_, v_x_432_);
lean_dec_ref(v___x_430_);
return v_res_434_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__10(lean_object* v___x_436_, lean_object* v_as_437_, size_t v_sz_438_, size_t v_i_439_, lean_object* v_b_440_){
_start:
{
uint8_t v___x_442_; 
v___x_442_ = lean_usize_dec_lt(v_i_439_, v_sz_438_);
if (v___x_442_ == 0)
{
lean_object* v___x_443_; 
v___x_443_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_443_, 0, v_b_440_);
return v___x_443_;
}
else
{
lean_object* v_a_444_; uint8_t v___x_445_; 
v_a_444_ = lean_array_uget_borrowed(v_as_437_, v_i_439_);
v___x_445_ = l_Array_contains___at___00Lean_Linter_Coe_coeLinter_spec__4(v___x_436_, v_a_444_);
if (v___x_445_ == 0)
{
lean_object* v___x_446_; lean_object* v___x_447_; lean_object* v___x_448_; lean_object* v___x_449_; lean_object* v___x_450_; 
v___x_446_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__10___closed__0));
lean_inc(v_a_444_);
v___x_447_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_a_444_, v___x_442_);
v___x_448_ = lean_string_append(v___x_446_, v___x_447_);
lean_dec_ref(v___x_447_);
v___x_449_ = lean_alloc_ctor(18, 1, 0);
lean_ctor_set(v___x_449_, 0, v___x_448_);
v___x_450_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_450_, 0, v___x_449_);
return v___x_450_;
}
else
{
lean_object* v___x_451_; size_t v___x_452_; size_t v___x_453_; 
v___x_451_ = lean_box(0);
v___x_452_ = ((size_t)1ULL);
v___x_453_ = lean_usize_add(v_i_439_, v___x_452_);
v_i_439_ = v___x_453_;
v_b_440_ = v___x_451_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__10___boxed(lean_object* v___x_455_, lean_object* v_as_456_, lean_object* v_sz_457_, lean_object* v_i_458_, lean_object* v_b_459_, lean_object* v___y_460_){
_start:
{
size_t v_sz_boxed_461_; size_t v_i_boxed_462_; lean_object* v_res_463_; 
v_sz_boxed_461_ = lean_unbox_usize(v_sz_457_);
lean_dec(v_sz_457_);
v_i_boxed_462_ = lean_unbox_usize(v_i_458_);
lean_dec(v_i_458_);
v_res_463_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__10(v___x_455_, v_as_456_, v_sz_boxed_461_, v_i_boxed_462_, v_b_459_);
lean_dec_ref(v_as_456_);
lean_dec_ref(v___x_455_);
return v_res_463_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00main_spec__13(lean_object* v_as_465_, size_t v_i_466_, size_t v_stop_467_, lean_object* v_b_468_){
_start:
{
lean_object* v___y_470_; uint8_t v___x_474_; 
v___x_474_ = lean_usize_dec_eq(v_i_466_, v_stop_467_);
if (v___x_474_ == 0)
{
lean_object* v___x_475_; lean_object* v___x_476_; uint8_t v___x_477_; 
v___x_475_ = lean_array_uget_borrowed(v_as_465_, v_i_466_);
v___x_476_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00main_spec__13___closed__0));
v___x_477_ = lean_string_dec_eq(v___x_475_, v___x_476_);
if (v___x_477_ == 0)
{
lean_object* v___x_478_; 
lean_inc(v___x_475_);
v___x_478_ = lean_array_push(v_b_468_, v___x_475_);
v___y_470_ = v___x_478_;
goto v___jp_469_;
}
else
{
v___y_470_ = v_b_468_;
goto v___jp_469_;
}
}
else
{
return v_b_468_;
}
v___jp_469_:
{
size_t v___x_471_; size_t v___x_472_; 
v___x_471_ = ((size_t)1ULL);
v___x_472_ = lean_usize_add(v_i_466_, v___x_471_);
v_i_466_ = v___x_472_;
v_b_468_ = v___y_470_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00main_spec__13___boxed(lean_object* v_as_479_, lean_object* v_i_480_, lean_object* v_stop_481_, lean_object* v_b_482_){
_start:
{
size_t v_i_boxed_483_; size_t v_stop_boxed_484_; lean_object* v_res_485_; 
v_i_boxed_483_ = lean_unbox_usize(v_i_480_);
lean_dec(v_i_480_);
v_stop_boxed_484_ = lean_unbox_usize(v_stop_481_);
lean_dec(v_stop_481_);
v_res_485_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00main_spec__13(v_as_479_, v_i_boxed_483_, v_stop_boxed_484_, v_b_482_);
lean_dec_ref(v_as_479_);
return v_res_485_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00main_spec__1___redArg(lean_object* v_a_487_, lean_object* v_a_488_, lean_object* v_range_489_, lean_object* v_b_490_, lean_object* v_i_491_){
_start:
{
lean_object* v_stop_493_; lean_object* v_step_494_; lean_object* v_a_496_; uint8_t v___x_499_; 
v_stop_493_ = lean_ctor_get(v_range_489_, 1);
v_step_494_ = lean_ctor_get(v_range_489_, 2);
v___x_499_ = lean_nat_dec_lt(v_i_491_, v_stop_493_);
if (v___x_499_ == 0)
{
lean_object* v___x_500_; 
lean_dec(v_i_491_);
lean_dec_ref(v_a_488_);
lean_dec(v_a_487_);
v___x_500_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_500_, 0, v_b_490_);
return v___x_500_;
}
else
{
lean_object* v___x_501_; lean_object* v___x_502_; lean_object* v___x_503_; lean_object* v___x_504_; lean_object* v___x_505_; lean_object* v___x_506_; uint8_t v___x_507_; 
v___x_501_ = ((lean_object*)(l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00main_spec__1___redArg___closed__0));
lean_inc(v_i_491_);
v___x_502_ = l_Nat_reprFast(v_i_491_);
v___x_503_ = lean_string_append(v___x_501_, v___x_502_);
lean_dec_ref(v___x_502_);
v___x_504_ = lean_box(0);
v___x_505_ = l_Lean_Name_str___override(v___x_504_, v___x_503_);
lean_inc(v_a_487_);
v___x_506_ = l_Lean_Name_append(v_a_487_, v___x_505_);
lean_inc(v___x_506_);
lean_inc_ref(v_a_488_);
v___x_507_ = l_Lean_Environment_contains(v_a_488_, v___x_506_, v___x_499_);
if (v___x_507_ == 0)
{
lean_dec(v___x_506_);
v_a_496_ = v_b_490_;
goto v___jp_495_;
}
else
{
lean_object* v___x_508_; 
v___x_508_ = l_Lean_NameSet_insert(v_b_490_, v___x_506_);
v_a_496_ = v___x_508_;
goto v___jp_495_;
}
}
v___jp_495_:
{
lean_object* v___x_497_; 
v___x_497_ = lean_nat_add(v_i_491_, v_step_494_);
lean_dec(v_i_491_);
v_b_490_ = v_a_496_;
v_i_491_ = v___x_497_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00main_spec__1___redArg___boxed(lean_object* v_a_509_, lean_object* v_a_510_, lean_object* v_range_511_, lean_object* v_b_512_, lean_object* v_i_513_, lean_object* v___y_514_){
_start:
{
lean_object* v_res_515_; 
v_res_515_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00main_spec__1___redArg(v_a_509_, v_a_510_, v_range_511_, v_b_512_, v_i_513_);
lean_dec_ref(v_range_511_);
return v_res_515_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00main_spec__2___redArg(lean_object* v_as_x27_516_, lean_object* v_b_517_){
_start:
{
if (lean_obj_tag(v_as_x27_516_) == 0)
{
lean_object* v___x_519_; 
v___x_519_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_519_, 0, v_b_517_);
return v___x_519_;
}
else
{
lean_object* v_head_520_; lean_object* v_tail_521_; lean_object* v___x_522_; 
v_head_520_ = lean_ctor_get(v_as_x27_516_, 0);
v_tail_521_ = lean_ctor_get(v_as_x27_516_, 1);
lean_inc(v_head_520_);
v___x_522_ = l_Lean_NameSet_insert(v_b_517_, v_head_520_);
v_as_x27_516_ = v_tail_521_;
v_b_517_ = v___x_522_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00main_spec__2___redArg___boxed(lean_object* v_as_x27_524_, lean_object* v_b_525_, lean_object* v___y_526_){
_start:
{
lean_object* v_res_527_; 
v_res_527_ = l_List_forIn_x27_loop___at___00main_spec__2___redArg(v_as_x27_524_, v_b_525_);
lean_dec(v_as_x27_524_);
return v_res_527_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00main_spec__3___redArg(lean_object* v_a_534_, lean_object* v_as_x27_535_, lean_object* v_b_536_){
_start:
{
if (lean_obj_tag(v_as_x27_535_) == 0)
{
lean_object* v___x_538_; 
lean_dec_ref(v_a_534_);
v___x_538_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_538_, 0, v_b_536_);
return v___x_538_;
}
else
{
lean_object* v_head_539_; lean_object* v_tail_540_; uint8_t v___x_541_; lean_object* v___x_542_; lean_object* v___x_543_; 
v_head_539_ = lean_ctor_get(v_as_x27_535_, 0);
v_tail_540_ = lean_ctor_get(v_as_x27_535_, 1);
v___x_541_ = 0;
lean_inc_n(v_head_539_, 2);
v___x_542_ = l_Lean_NameSet_insert(v_b_536_, v_head_539_);
lean_inc_ref(v_a_534_);
v___x_543_ = l_Lean_Environment_find_x3f(v_a_534_, v_head_539_, v___x_541_);
if (lean_obj_tag(v___x_543_) == 1)
{
lean_object* v_val_544_; 
v_val_544_ = lean_ctor_get(v___x_543_, 0);
lean_inc(v_val_544_);
lean_dec_ref_known(v___x_543_, 1);
if (lean_obj_tag(v_val_544_) == 5)
{
lean_object* v_val_545_; lean_object* v_all_546_; lean_object* v_ctors_547_; uint8_t v___x_548_; lean_object* v___x_549_; lean_object* v_S_x27_551_; lean_object* v___x_556_; lean_object* v_a_557_; lean_object* v___x_558_; lean_object* v_a_559_; lean_object* v___x_560_; lean_object* v___x_561_; uint8_t v___x_562_; 
v_val_545_ = lean_ctor_get(v_val_544_, 0);
lean_inc_ref(v_val_545_);
lean_dec_ref_known(v_val_544_, 1);
v_all_546_ = lean_ctor_get(v_val_545_, 3);
lean_inc(v_all_546_);
v_ctors_547_ = lean_ctor_get(v_val_545_, 4);
lean_inc(v_ctors_547_);
lean_dec_ref(v_val_545_);
v___x_548_ = 1;
v___x_549_ = lean_unsigned_to_nat(1u);
v___x_556_ = l_List_forIn_x27_loop___at___00main_spec__2___redArg(v_all_546_, v___x_542_);
lean_dec(v_all_546_);
v_a_557_ = lean_ctor_get(v___x_556_, 0);
lean_inc(v_a_557_);
lean_dec_ref(v___x_556_);
v___x_558_ = l_List_forIn_x27_loop___at___00main_spec__2___redArg(v_ctors_547_, v_a_557_);
lean_dec(v_ctors_547_);
v_a_559_ = lean_ctor_get(v___x_558_, 0);
lean_inc(v_a_559_);
lean_dec_ref(v___x_558_);
v___x_560_ = ((lean_object*)(l_List_forIn_x27_loop___at___00main_spec__3___redArg___closed__2));
lean_inc(v_head_539_);
v___x_561_ = l_Lean_Name_append(v_head_539_, v___x_560_);
lean_inc(v___x_561_);
lean_inc_ref(v_a_534_);
v___x_562_ = l_Lean_Environment_contains(v_a_534_, v___x_561_, v___x_548_);
if (v___x_562_ == 0)
{
lean_dec(v___x_561_);
v_S_x27_551_ = v_a_559_;
goto v___jp_550_;
}
else
{
lean_object* v___x_563_; 
v___x_563_ = l_Lean_NameSet_insert(v_a_559_, v___x_561_);
v_S_x27_551_ = v___x_563_;
goto v___jp_550_;
}
v___jp_550_:
{
lean_object* v___x_552_; lean_object* v___x_553_; lean_object* v_a_554_; 
v___x_552_ = ((lean_object*)(l_List_forIn_x27_loop___at___00main_spec__3___redArg___closed__0));
lean_inc_ref(v_a_534_);
lean_inc(v_head_539_);
v___x_553_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00main_spec__1___redArg(v_head_539_, v_a_534_, v___x_552_, v_S_x27_551_, v___x_549_);
v_a_554_ = lean_ctor_get(v___x_553_, 0);
lean_inc(v_a_554_);
lean_dec_ref(v___x_553_);
v_as_x27_535_ = v_tail_540_;
v_b_536_ = v_a_554_;
goto _start;
}
}
else
{
lean_dec(v_val_544_);
v_as_x27_535_ = v_tail_540_;
v_b_536_ = v___x_542_;
goto _start;
}
}
else
{
lean_dec(v___x_543_);
v_as_x27_535_ = v_tail_540_;
v_b_536_ = v___x_542_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00main_spec__3___redArg___boxed(lean_object* v_a_566_, lean_object* v_as_x27_567_, lean_object* v_b_568_, lean_object* v___y_569_){
_start:
{
lean_object* v_res_570_; 
v_res_570_ = l_List_forIn_x27_loop___at___00main_spec__3___redArg(v_a_566_, v_as_x27_567_, v_b_568_);
lean_dec(v_as_x27_567_);
return v_res_570_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__4(lean_object* v_a_571_, lean_object* v_init_572_, lean_object* v_x_573_){
_start:
{
if (lean_obj_tag(v_x_573_) == 0)
{
lean_object* v_k_575_; lean_object* v_l_576_; lean_object* v_r_577_; lean_object* v___x_578_; uint8_t v___x_579_; lean_object* v___x_580_; 
v_k_575_ = lean_ctor_get(v_x_573_, 1);
lean_inc(v_k_575_);
v_l_576_ = lean_ctor_get(v_x_573_, 3);
lean_inc(v_l_576_);
v_r_577_ = lean_ctor_get(v_x_573_, 4);
lean_inc(v_r_577_);
lean_dec_ref_known(v_x_573_, 5);
v___x_578_ = lean_box(0);
v___x_579_ = 0;
lean_inc_ref(v_a_571_);
v___x_580_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__4(v_a_571_, v_init_572_, v_l_576_);
if (lean_obj_tag(v___x_580_) == 0)
{
lean_object* v_a_581_; lean_object* v_a_582_; lean_object* v___y_584_; lean_object* v___y_589_; lean_object* v___x_597_; 
v_a_581_ = lean_ctor_get(v___x_580_, 0);
lean_inc(v_a_581_);
lean_dec_ref_known(v___x_580_, 1);
v_a_582_ = lean_ctor_get(v_a_581_, 0);
lean_inc(v_a_582_);
lean_dec(v_a_581_);
lean_inc_ref(v_a_571_);
v___x_597_ = l_Lean_Environment_find_x3f(v_a_571_, v_k_575_, v___x_579_);
if (lean_obj_tag(v___x_597_) == 0)
{
lean_object* v___x_598_; lean_object* v___x_599_; 
v___x_598_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_forInStep___at___00Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__12_spec__15___closed__17, &l_Std_DTreeMap_Internal_Impl_forInStep___at___00Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__12_spec__15___closed__17_once, _init_l_Std_DTreeMap_Internal_Impl_forInStep___at___00Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__12_spec__15___closed__17);
v___x_599_ = l_panic___at___00__private_Lean_Compiler_LCNF_EmitC_0__Lean_Compiler_LCNF_emitMainFnIfNeeded_emitMainFn_spec__0(v___x_598_);
v___y_589_ = v___x_599_;
goto v___jp_588_;
}
else
{
lean_object* v_val_600_; 
v_val_600_ = lean_ctor_get(v___x_597_, 0);
lean_inc(v_val_600_);
lean_dec_ref_known(v___x_597_, 1);
v___y_589_ = v_val_600_;
goto v___jp_588_;
}
v___jp_583_:
{
lean_object* v___x_585_; lean_object* v_a_586_; 
lean_inc_ref(v_a_571_);
v___x_585_ = l_List_forIn_x27_loop___at___00main_spec__3___redArg(v_a_571_, v___y_584_, v_a_582_);
lean_dec(v___y_584_);
v_a_586_ = lean_ctor_get(v___x_585_, 0);
lean_inc(v_a_586_);
lean_dec_ref(v___x_585_);
v_init_572_ = v_a_586_;
v_x_573_ = v_r_577_;
goto _start;
}
v___jp_588_:
{
switch(lean_obj_tag(v___y_589_))
{
case 5:
{
lean_object* v_val_590_; lean_object* v_all_591_; 
v_val_590_ = lean_ctor_get(v___y_589_, 0);
lean_inc_ref(v_val_590_);
lean_dec_ref_known(v___y_589_, 1);
v_all_591_ = lean_ctor_get(v_val_590_, 3);
lean_inc(v_all_591_);
lean_dec_ref(v_val_590_);
v___y_584_ = v_all_591_;
goto v___jp_583_;
}
case 6:
{
lean_object* v_val_592_; lean_object* v_induct_593_; lean_object* v___x_594_; 
v_val_592_ = lean_ctor_get(v___y_589_, 0);
lean_inc_ref(v_val_592_);
lean_dec_ref_known(v___y_589_, 1);
v_induct_593_ = lean_ctor_get(v_val_592_, 1);
lean_inc(v_induct_593_);
lean_dec_ref(v_val_592_);
v___x_594_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_594_, 0, v_induct_593_);
lean_ctor_set(v___x_594_, 1, v___x_578_);
v___y_584_ = v___x_594_;
goto v___jp_583_;
}
case 7:
{
lean_object* v_val_595_; lean_object* v_all_596_; 
v_val_595_ = lean_ctor_get(v___y_589_, 0);
lean_inc_ref(v_val_595_);
lean_dec_ref_known(v___y_589_, 1);
v_all_596_ = lean_ctor_get(v_val_595_, 1);
lean_inc(v_all_596_);
lean_dec_ref(v_val_595_);
v___y_584_ = v_all_596_;
goto v___jp_583_;
}
default: 
{
lean_dec_ref(v___y_589_);
v___y_584_ = v___x_578_;
goto v___jp_583_;
}
}
}
}
else
{
lean_dec(v_r_577_);
lean_dec(v_k_575_);
lean_dec_ref(v_a_571_);
return v___x_580_;
}
}
else
{
lean_object* v___x_601_; lean_object* v___x_602_; 
lean_dec_ref(v_a_571_);
v___x_601_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_601_, 0, v_init_572_);
v___x_602_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_602_, 0, v___x_601_);
return v___x_602_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__4___boxed(lean_object* v_a_603_, lean_object* v_init_604_, lean_object* v_x_605_, lean_object* v___y_606_){
_start:
{
lean_object* v_res_607_; 
v_res_607_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__4(v_a_603_, v_init_604_, v_x_605_);
return v_res_607_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00main_spec__5___redArg(lean_object* v_a_608_, lean_object* v_range_609_, lean_object* v_b_610_, lean_object* v_i_611_){
_start:
{
lean_object* v_stop_613_; lean_object* v_step_614_; lean_object* v_a_616_; uint8_t v___x_619_; 
v_stop_613_ = lean_ctor_get(v_range_609_, 1);
v_step_614_ = lean_ctor_get(v_range_609_, 2);
v___x_619_ = lean_nat_dec_lt(v_i_611_, v_stop_613_);
if (v___x_619_ == 0)
{
lean_object* v___x_620_; 
lean_dec(v_i_611_);
lean_dec_ref(v_a_608_);
v___x_620_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_620_, 0, v_b_610_);
return v___x_620_;
}
else
{
lean_object* v___x_621_; 
lean_inc(v_b_610_);
lean_inc_ref(v_a_608_);
v___x_621_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__4(v_a_608_, v_b_610_, v_b_610_);
if (lean_obj_tag(v___x_621_) == 0)
{
lean_object* v_a_622_; lean_object* v_a_623_; 
v_a_622_ = lean_ctor_get(v___x_621_, 0);
lean_inc(v_a_622_);
lean_dec_ref_known(v___x_621_, 1);
v_a_623_ = lean_ctor_get(v_a_622_, 0);
lean_inc(v_a_623_);
lean_dec(v_a_622_);
v_a_616_ = v_a_623_;
goto v___jp_615_;
}
else
{
lean_object* v_a_624_; lean_object* v___x_626_; uint8_t v_isShared_627_; uint8_t v_isSharedCheck_631_; 
lean_dec(v_i_611_);
lean_dec_ref(v_a_608_);
v_a_624_ = lean_ctor_get(v___x_621_, 0);
v_isSharedCheck_631_ = !lean_is_exclusive(v___x_621_);
if (v_isSharedCheck_631_ == 0)
{
v___x_626_ = v___x_621_;
v_isShared_627_ = v_isSharedCheck_631_;
goto v_resetjp_625_;
}
else
{
lean_inc(v_a_624_);
lean_dec(v___x_621_);
v___x_626_ = lean_box(0);
v_isShared_627_ = v_isSharedCheck_631_;
goto v_resetjp_625_;
}
v_resetjp_625_:
{
lean_object* v___x_629_; 
if (v_isShared_627_ == 0)
{
v___x_629_ = v___x_626_;
goto v_reusejp_628_;
}
else
{
lean_object* v_reuseFailAlloc_630_; 
v_reuseFailAlloc_630_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_630_, 0, v_a_624_);
v___x_629_ = v_reuseFailAlloc_630_;
goto v_reusejp_628_;
}
v_reusejp_628_:
{
return v___x_629_;
}
}
}
}
v___jp_615_:
{
lean_object* v___x_617_; 
v___x_617_ = lean_nat_add(v_i_611_, v_step_614_);
lean_dec(v_i_611_);
v_b_610_ = v_a_616_;
v_i_611_ = v___x_617_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00main_spec__5___redArg___boxed(lean_object* v_a_632_, lean_object* v_range_633_, lean_object* v_b_634_, lean_object* v_i_635_, lean_object* v___y_636_){
_start:
{
lean_object* v_res_637_; 
v_res_637_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00main_spec__5___redArg(v_a_632_, v_range_633_, v_b_634_, v_i_635_);
lean_dec_ref(v_range_633_);
return v_res_637_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__11_spec__13(lean_object* v___y_638_, lean_object* v_a_639_, lean_object* v___x_640_, lean_object* v_init_641_, lean_object* v_x_642_){
_start:
{
if (lean_obj_tag(v_x_642_) == 0)
{
lean_object* v_k_644_; lean_object* v_l_645_; lean_object* v_r_646_; lean_object* v___x_647_; lean_object* v___x_648_; lean_object* v_a_649_; lean_object* v_a_650_; lean_object* v___y_652_; lean_object* v___x_657_; 
v_k_644_ = lean_ctor_get(v_x_642_, 1);
lean_inc(v_k_644_);
v_l_645_ = lean_ctor_get(v_x_642_, 3);
lean_inc(v_l_645_);
v_r_646_ = lean_ctor_get(v_x_642_, 4);
lean_inc(v_r_646_);
lean_dec_ref_known(v_x_642_, 5);
v___x_647_ = lean_box(0);
v___x_648_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__11_spec__13(v___y_638_, v_a_639_, v___x_640_, v_init_641_, v_l_645_);
v_a_649_ = lean_ctor_get(v___x_648_, 0);
lean_inc(v_a_649_);
lean_dec_ref(v___x_648_);
v_a_650_ = lean_ctor_get(v_a_649_, 0);
lean_inc(v_a_650_);
lean_dec(v_a_649_);
v___x_657_ = l_Lean_Environment_getModuleIdxFor_x3f(v_a_639_, v_k_644_);
if (lean_obj_tag(v___x_657_) == 0)
{
lean_object* v___x_658_; 
v___x_658_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_forInStep___at___00Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__12_spec__15___closed__13));
v___y_652_ = v___x_658_;
goto v___jp_651_;
}
else
{
lean_object* v_val_659_; lean_object* v___x_660_; 
v_val_659_ = lean_ctor_get(v___x_657_, 0);
lean_inc(v_val_659_);
lean_dec_ref_known(v___x_657_, 1);
v___x_660_ = lean_array_get_borrowed(v___x_647_, v___x_640_, v_val_659_);
lean_dec(v_val_659_);
v___y_652_ = v___x_660_;
goto v___jp_651_;
}
v___jp_651_:
{
uint8_t v___x_653_; 
v___x_653_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_NameMap_contains_spec__0___redArg(v___y_652_, v___y_638_);
if (v___x_653_ == 0)
{
lean_dec(v_k_644_);
v_init_641_ = v_a_650_;
v_x_642_ = v_r_646_;
goto _start;
}
else
{
lean_object* v___x_655_; 
v___x_655_ = l_Lean_NameSet_insert(v_a_650_, v_k_644_);
v_init_641_ = v___x_655_;
v_x_642_ = v_r_646_;
goto _start;
}
}
}
else
{
lean_object* v___x_661_; lean_object* v___x_662_; 
v___x_661_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_661_, 0, v_init_641_);
v___x_662_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_662_, 0, v___x_661_);
return v___x_662_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__11_spec__13___boxed(lean_object* v___y_663_, lean_object* v_a_664_, lean_object* v___x_665_, lean_object* v_init_666_, lean_object* v_x_667_, lean_object* v___y_668_){
_start:
{
lean_object* v_res_669_; 
v_res_669_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__11_spec__13(v___y_663_, v_a_664_, v___x_665_, v_init_666_, v_x_667_);
lean_dec_ref(v___x_665_);
lean_dec_ref(v_a_664_);
lean_dec(v___y_663_);
return v_res_669_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__11(lean_object* v_a_670_, lean_object* v___x_671_, lean_object* v___y_672_, lean_object* v_init_673_, lean_object* v_x_674_){
_start:
{
if (lean_obj_tag(v_x_674_) == 0)
{
lean_object* v_k_676_; lean_object* v_l_677_; lean_object* v_r_678_; lean_object* v___x_679_; lean_object* v___x_680_; lean_object* v_a_681_; lean_object* v_a_682_; lean_object* v___y_684_; lean_object* v___x_689_; 
v_k_676_ = lean_ctor_get(v_x_674_, 1);
lean_inc(v_k_676_);
v_l_677_ = lean_ctor_get(v_x_674_, 3);
lean_inc(v_l_677_);
v_r_678_ = lean_ctor_get(v_x_674_, 4);
lean_inc(v_r_678_);
lean_dec_ref_known(v_x_674_, 5);
v___x_679_ = lean_box(0);
v___x_680_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__11_spec__13(v___y_672_, v_a_670_, v___x_671_, v_init_673_, v_l_677_);
v_a_681_ = lean_ctor_get(v___x_680_, 0);
lean_inc(v_a_681_);
lean_dec_ref(v___x_680_);
v_a_682_ = lean_ctor_get(v_a_681_, 0);
lean_inc(v_a_682_);
lean_dec(v_a_681_);
v___x_689_ = l_Lean_Environment_getModuleIdxFor_x3f(v_a_670_, v_k_676_);
if (lean_obj_tag(v___x_689_) == 0)
{
lean_object* v___x_690_; 
v___x_690_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_forInStep___at___00Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__12_spec__15___closed__13));
v___y_684_ = v___x_690_;
goto v___jp_683_;
}
else
{
lean_object* v_val_691_; lean_object* v___x_692_; 
v_val_691_ = lean_ctor_get(v___x_689_, 0);
lean_inc(v_val_691_);
lean_dec_ref_known(v___x_689_, 1);
v___x_692_ = lean_array_get_borrowed(v___x_679_, v___x_671_, v_val_691_);
lean_dec(v_val_691_);
v___y_684_ = v___x_692_;
goto v___jp_683_;
}
v___jp_683_:
{
uint8_t v___x_685_; 
v___x_685_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_NameMap_contains_spec__0___redArg(v___y_684_, v___y_672_);
if (v___x_685_ == 0)
{
lean_object* v___x_686_; 
lean_dec(v_k_676_);
v___x_686_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__11_spec__13(v___y_672_, v_a_670_, v___x_671_, v_a_682_, v_r_678_);
return v___x_686_;
}
else
{
lean_object* v___x_687_; lean_object* v___x_688_; 
v___x_687_ = l_Lean_NameSet_insert(v_a_682_, v_k_676_);
v___x_688_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__11_spec__13(v___y_672_, v_a_670_, v___x_671_, v___x_687_, v_r_678_);
return v___x_688_;
}
}
}
else
{
lean_object* v___x_693_; lean_object* v___x_694_; 
v___x_693_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_693_, 0, v_init_673_);
v___x_694_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_694_, 0, v___x_693_);
return v___x_694_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__11___boxed(lean_object* v_a_695_, lean_object* v___x_696_, lean_object* v___y_697_, lean_object* v_init_698_, lean_object* v_x_699_, lean_object* v___y_700_){
_start:
{
lean_object* v_res_701_; 
v_res_701_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__11(v_a_695_, v___x_696_, v___y_697_, v_init_698_, v_x_699_);
lean_dec(v___y_697_);
lean_dec_ref(v___x_696_);
lean_dec_ref(v_a_695_);
return v_res_701_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__9(lean_object* v_a_729_, lean_object* v_a_730_, lean_object* v_init_731_, lean_object* v_x_732_){
_start:
{
if (lean_obj_tag(v_x_732_) == 0)
{
lean_object* v_k_734_; lean_object* v_l_735_; lean_object* v_r_736_; lean_object* v___x_737_; uint8_t v___x_738_; lean_object* v___x_739_; lean_object* v_a_740_; lean_object* v_a_741_; lean_object* v___y_743_; uint8_t v___x_746_; 
v_k_734_ = lean_ctor_get(v_x_732_, 1);
lean_inc(v_k_734_);
v_l_735_ = lean_ctor_get(v_x_732_, 3);
lean_inc(v_l_735_);
v_r_736_ = lean_ctor_get(v_x_732_, 4);
lean_inc(v_r_736_);
lean_dec_ref_known(v_x_732_, 5);
v___x_737_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__9___closed__11));
v___x_738_ = 0;
lean_inc_ref(v_a_730_);
v___x_739_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__9(v_a_729_, v_a_730_, v_init_731_, v_l_735_);
v_a_740_ = lean_ctor_get(v___x_739_, 0);
lean_inc(v_a_740_);
lean_dec_ref(v___x_739_);
v_a_741_ = lean_ctor_get(v_a_740_, 0);
lean_inc(v_a_741_);
lean_dec(v_a_740_);
v___x_746_ = l_Std_DTreeMap_Internal_Impl_contains___at___00Lean_NameMap_contains_spec__0___redArg(v_k_734_, v_a_729_);
if (v___x_746_ == 0)
{
uint8_t v___x_747_; 
v___x_747_ = l_List_elem___at___00__private_Lean_Linter_DocsOnAlt_0__Lean_Linter_DocsOnAlt_docsOnAlt_spec__0(v_k_734_, v___x_737_);
if (v___x_747_ == 0)
{
lean_object* v___x_748_; 
lean_inc_ref(v_a_730_);
v___x_748_ = l_Lean_Environment_find_x3f(v_a_730_, v_k_734_, v___x_738_);
if (lean_obj_tag(v___x_748_) == 0)
{
lean_object* v___x_749_; lean_object* v___x_750_; 
v___x_749_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_forInStep___at___00Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__12_spec__15___closed__17, &l_Std_DTreeMap_Internal_Impl_forInStep___at___00Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__12_spec__15___closed__17_once, _init_l_Std_DTreeMap_Internal_Impl_forInStep___at___00Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__12_spec__15___closed__17);
v___x_750_ = l_panic___at___00__private_Lean_Compiler_LCNF_EmitC_0__Lean_Compiler_LCNF_emitMainFnIfNeeded_emitMainFn_spec__0(v___x_749_);
v___y_743_ = v___x_750_;
goto v___jp_742_;
}
else
{
lean_object* v_val_751_; 
v_val_751_ = lean_ctor_get(v___x_748_, 0);
lean_inc(v_val_751_);
lean_dec_ref_known(v___x_748_, 1);
v___y_743_ = v_val_751_;
goto v___jp_742_;
}
}
else
{
lean_dec(v_k_734_);
v_init_731_ = v_a_741_;
v_x_732_ = v_r_736_;
goto _start;
}
}
else
{
lean_dec(v_k_734_);
v_init_731_ = v_a_741_;
v_x_732_ = v_r_736_;
goto _start;
}
v___jp_742_:
{
lean_object* v___x_744_; 
v___x_744_ = lean_environment_add(v_a_741_, v___y_743_);
v_init_731_ = v___x_744_;
v_x_732_ = v_r_736_;
goto _start;
}
}
else
{
lean_object* v___x_754_; lean_object* v___x_755_; 
lean_dec_ref(v_a_730_);
v___x_754_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_754_, 0, v_init_731_);
v___x_755_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_755_, 0, v___x_754_);
return v___x_755_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__9___boxed(lean_object* v_a_756_, lean_object* v_a_757_, lean_object* v_init_758_, lean_object* v_x_759_, lean_object* v___y_760_){
_start:
{
lean_object* v_res_761_; 
v_res_761_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__9(v_a_756_, v_a_757_, v_init_758_, v_x_759_);
lean_dec(v_a_756_);
return v_res_761_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__8_spec__9(lean_object* v_a_764_, lean_object* v___x_765_, lean_object* v_init_766_, lean_object* v_x_767_){
_start:
{
if (lean_obj_tag(v_x_767_) == 0)
{
lean_object* v_k_769_; lean_object* v_l_770_; lean_object* v_r_771_; lean_object* v___x_772_; lean_object* v___x_773_; lean_object* v_a_774_; lean_object* v_a_775_; lean_object* v___y_777_; lean_object* v___x_783_; 
v_k_769_ = lean_ctor_get(v_x_767_, 1);
lean_inc(v_k_769_);
v_l_770_ = lean_ctor_get(v_x_767_, 3);
lean_inc(v_l_770_);
v_r_771_ = lean_ctor_get(v_x_767_, 4);
lean_inc(v_r_771_);
lean_dec_ref_known(v_x_767_, 5);
v___x_772_ = lean_box(0);
v___x_773_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__8_spec__9(v_a_764_, v___x_765_, v_init_766_, v_l_770_);
v_a_774_ = lean_ctor_get(v___x_773_, 0);
lean_inc(v_a_774_);
lean_dec_ref(v___x_773_);
v_a_775_ = lean_ctor_get(v_a_774_, 0);
lean_inc(v_a_775_);
lean_dec(v_a_774_);
v___x_783_ = l_Lean_Environment_getModuleIdxFor_x3f(v_a_764_, v_k_769_);
if (lean_obj_tag(v___x_783_) == 0)
{
lean_object* v___x_784_; 
v___x_784_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_forInStep___at___00Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__12_spec__15___closed__13));
v___y_777_ = v___x_784_;
goto v___jp_776_;
}
else
{
lean_object* v_val_785_; lean_object* v___x_786_; 
v_val_785_ = lean_ctor_get(v___x_783_, 0);
lean_inc(v_val_785_);
lean_dec_ref_known(v___x_783_, 1);
v___x_786_ = lean_array_get_borrowed(v___x_772_, v___x_765_, v_val_785_);
lean_dec(v_val_785_);
lean_inc(v___x_786_);
v___y_777_ = v___x_786_;
goto v___jp_776_;
}
v___jp_776_:
{
lean_object* v___x_778_; lean_object* v___x_779_; lean_object* v___x_780_; lean_object* v___x_781_; 
v___x_778_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_forInStep___at___00Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__8_spec__9___closed__0));
v___x_779_ = l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_Linter_EnvLinter_sortResults_spec__2___redArg(v_a_775_, v___y_777_, v___x_778_);
v___x_780_ = lean_array_push(v___x_779_, v_k_769_);
v___x_781_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Compiler_LCNF_EmitC_0__Lean_Compiler_LCNF_Arg_toCString_spec__1___redArg(v_a_775_, v___y_777_, v___x_780_);
v_init_766_ = v___x_781_;
v_x_767_ = v_r_771_;
goto _start;
}
}
else
{
lean_object* v___x_787_; lean_object* v___x_788_; 
v___x_787_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_787_, 0, v_init_766_);
v___x_788_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_788_, 0, v___x_787_);
return v___x_788_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__8_spec__9___boxed(lean_object* v_a_789_, lean_object* v___x_790_, lean_object* v_init_791_, lean_object* v_x_792_, lean_object* v___y_793_){
_start:
{
lean_object* v_res_794_; 
v_res_794_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__8_spec__9(v_a_789_, v___x_790_, v_init_791_, v_x_792_);
lean_dec_ref(v___x_790_);
lean_dec_ref(v_a_789_);
return v_res_794_;
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__8(lean_object* v_a_795_, lean_object* v___x_796_, lean_object* v_init_797_, lean_object* v_x_798_){
_start:
{
if (lean_obj_tag(v_x_798_) == 0)
{
lean_object* v_k_800_; lean_object* v_l_801_; lean_object* v_r_802_; lean_object* v___x_803_; lean_object* v___x_804_; lean_object* v_a_805_; lean_object* v_a_806_; lean_object* v___y_808_; lean_object* v___x_814_; 
v_k_800_ = lean_ctor_get(v_x_798_, 1);
lean_inc(v_k_800_);
v_l_801_ = lean_ctor_get(v_x_798_, 3);
lean_inc(v_l_801_);
v_r_802_ = lean_ctor_get(v_x_798_, 4);
lean_inc(v_r_802_);
lean_dec_ref_known(v_x_798_, 5);
v___x_803_ = lean_box(0);
v___x_804_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__8_spec__9(v_a_795_, v___x_796_, v_init_797_, v_l_801_);
v_a_805_ = lean_ctor_get(v___x_804_, 0);
lean_inc(v_a_805_);
lean_dec_ref(v___x_804_);
v_a_806_ = lean_ctor_get(v_a_805_, 0);
lean_inc(v_a_806_);
lean_dec(v_a_805_);
v___x_814_ = l_Lean_Environment_getModuleIdxFor_x3f(v_a_795_, v_k_800_);
if (lean_obj_tag(v___x_814_) == 0)
{
lean_object* v___x_815_; 
v___x_815_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_forInStep___at___00Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__12_spec__15___closed__13));
v___y_808_ = v___x_815_;
goto v___jp_807_;
}
else
{
lean_object* v_val_816_; lean_object* v___x_817_; 
v_val_816_ = lean_ctor_get(v___x_814_, 0);
lean_inc(v_val_816_);
lean_dec_ref_known(v___x_814_, 1);
v___x_817_ = lean_array_get_borrowed(v___x_803_, v___x_796_, v_val_816_);
lean_dec(v_val_816_);
lean_inc(v___x_817_);
v___y_808_ = v___x_817_;
goto v___jp_807_;
}
v___jp_807_:
{
lean_object* v___x_809_; lean_object* v___x_810_; lean_object* v___x_811_; lean_object* v___x_812_; lean_object* v___x_813_; 
v___x_809_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_forInStep___at___00Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__8_spec__9___closed__0));
v___x_810_ = l_Std_DHashMap_Internal_Raw_u2080_Const_getD___at___00Lean_Linter_EnvLinter_sortResults_spec__2___redArg(v_a_806_, v___y_808_, v___x_809_);
v___x_811_ = lean_array_push(v___x_810_, v_k_800_);
v___x_812_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Compiler_LCNF_EmitC_0__Lean_Compiler_LCNF_Arg_toCString_spec__1___redArg(v_a_806_, v___y_808_, v___x_811_);
v___x_813_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__8_spec__9(v_a_795_, v___x_796_, v___x_812_, v_r_802_);
return v___x_813_;
}
}
else
{
lean_object* v___x_818_; lean_object* v___x_819_; 
v___x_818_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_818_, 0, v_init_797_);
v___x_819_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_819_, 0, v___x_818_);
return v___x_819_;
}
}
}
LEAN_EXPORT lean_object* l_Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__8___boxed(lean_object* v_a_820_, lean_object* v___x_821_, lean_object* v_init_822_, lean_object* v_x_823_, lean_object* v___y_824_){
_start:
{
lean_object* v_res_825_; 
v_res_825_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__8(v_a_820_, v___x_821_, v_init_822_, v_x_823_);
lean_dec_ref(v___x_821_);
lean_dec_ref(v_a_820_);
return v_res_825_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__6___closed__2(void){
_start:
{
lean_object* v___x_829_; lean_object* v___x_830_; lean_object* v___x_831_; 
v___x_829_ = lean_box(0);
v___x_830_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__6___closed__1));
v___x_831_ = l_Lean_Expr_const___override(v___x_830_, v___x_829_);
return v___x_831_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__6(lean_object* v___y_833_, lean_object* v_a_834_, lean_object* v_as_835_, size_t v_sz_836_, size_t v_i_837_, lean_object* v_b_838_){
_start:
{
uint8_t v___x_840_; 
v___x_840_ = lean_usize_dec_lt(v_i_837_, v_sz_836_);
if (v___x_840_ == 0)
{
lean_object* v___x_841_; 
lean_dec_ref(v_a_834_);
v___x_841_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_841_, 0, v_b_838_);
return v___x_841_;
}
else
{
uint8_t v___x_842_; lean_object* v_a_843_; lean_object* v_ci_845_; lean_object* v___y_851_; lean_object* v___x_938_; 
v___x_842_ = 0;
v_a_843_ = lean_array_uget_borrowed(v_as_835_, v_i_837_);
lean_inc(v_a_843_);
lean_inc_ref(v_a_834_);
v___x_938_ = l_Lean_Environment_find_x3f(v_a_834_, v_a_843_, v___x_842_);
if (lean_obj_tag(v___x_938_) == 0)
{
lean_object* v___x_939_; lean_object* v___x_940_; 
v___x_939_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_forInStep___at___00Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__12_spec__15___closed__17, &l_Std_DTreeMap_Internal_Impl_forInStep___at___00Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__12_spec__15___closed__17_once, _init_l_Std_DTreeMap_Internal_Impl_forInStep___at___00Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__12_spec__15___closed__17);
v___x_940_ = l_panic___at___00__private_Lean_Compiler_LCNF_EmitC_0__Lean_Compiler_LCNF_emitMainFnIfNeeded_emitMainFn_spec__0(v___x_939_);
v___y_851_ = v___x_940_;
goto v___jp_850_;
}
else
{
lean_object* v_val_941_; 
v_val_941_ = lean_ctor_get(v___x_938_, 0);
lean_inc(v_val_941_);
lean_dec_ref_known(v___x_938_, 1);
v___y_851_ = v_val_941_;
goto v___jp_850_;
}
v___jp_844_:
{
lean_object* v___x_846_; size_t v___x_847_; size_t v___x_848_; 
lean_inc(v_a_843_);
v___x_846_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Compiler_LCNF_EmitC_0__Lean_Compiler_LCNF_Arg_toCString_spec__1___redArg(v_b_838_, v_a_843_, v_ci_845_);
v___x_847_ = ((size_t)1ULL);
v___x_848_ = lean_usize_add(v_i_837_, v___x_847_);
v_i_837_ = v___x_848_;
v_b_838_ = v___x_846_;
goto _start;
}
v___jp_850_:
{
lean_object* v___x_852_; uint8_t v___x_853_; 
lean_inc(v_a_843_);
v___x_852_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_852_, 0, v_a_843_);
v___x_853_ = l_instBEqOption_beq___at___00Lean_PostprocessTraces_ofClass_spec__0(v___y_833_, v___x_852_);
lean_dec_ref_known(v___x_852_, 1);
if (v___x_853_ == 0)
{
v_ci_845_ = v___y_851_;
goto v___jp_844_;
}
else
{
switch(lean_obj_tag(v___y_851_))
{
case 2:
{
lean_object* v_val_854_; lean_object* v___x_856_; uint8_t v_isShared_857_; uint8_t v_isSharedCheck_894_; 
v_val_854_ = lean_ctor_get(v___y_851_, 0);
v_isSharedCheck_894_ = !lean_is_exclusive(v___y_851_);
if (v_isSharedCheck_894_ == 0)
{
v___x_856_ = v___y_851_;
v_isShared_857_ = v_isSharedCheck_894_;
goto v_resetjp_855_;
}
else
{
lean_inc(v_val_854_);
lean_dec(v___y_851_);
v___x_856_ = lean_box(0);
v_isShared_857_ = v_isSharedCheck_894_;
goto v_resetjp_855_;
}
v_resetjp_855_:
{
lean_object* v_toConstantVal_858_; lean_object* v_value_859_; lean_object* v_all_860_; lean_object* v___x_862_; uint8_t v_isShared_863_; uint8_t v_isSharedCheck_893_; 
v_toConstantVal_858_ = lean_ctor_get(v_val_854_, 0);
v_value_859_ = lean_ctor_get(v_val_854_, 1);
v_all_860_ = lean_ctor_get(v_val_854_, 2);
v_isSharedCheck_893_ = !lean_is_exclusive(v_val_854_);
if (v_isSharedCheck_893_ == 0)
{
v___x_862_ = v_val_854_;
v_isShared_863_ = v_isSharedCheck_893_;
goto v_resetjp_861_;
}
else
{
lean_inc(v_all_860_);
lean_inc(v_value_859_);
lean_inc(v_toConstantVal_858_);
lean_dec(v_val_854_);
v___x_862_ = lean_box(0);
v_isShared_863_ = v_isSharedCheck_893_;
goto v_resetjp_861_;
}
v_resetjp_861_:
{
lean_object* v_name_864_; lean_object* v_levelParams_865_; lean_object* v___x_867_; uint8_t v_isShared_868_; uint8_t v_isSharedCheck_891_; 
v_name_864_ = lean_ctor_get(v_toConstantVal_858_, 0);
v_levelParams_865_ = lean_ctor_get(v_toConstantVal_858_, 1);
v_isSharedCheck_891_ = !lean_is_exclusive(v_toConstantVal_858_);
if (v_isSharedCheck_891_ == 0)
{
lean_object* v_unused_892_; 
v_unused_892_ = lean_ctor_get(v_toConstantVal_858_, 2);
lean_dec(v_unused_892_);
v___x_867_ = v_toConstantVal_858_;
v_isShared_868_ = v_isSharedCheck_891_;
goto v_resetjp_866_;
}
else
{
lean_inc(v_levelParams_865_);
lean_inc(v_name_864_);
lean_dec(v_toConstantVal_858_);
v___x_867_ = lean_box(0);
v_isShared_868_ = v_isSharedCheck_891_;
goto v_resetjp_866_;
}
v_resetjp_866_:
{
lean_object* v___x_869_; lean_object* v___x_871_; 
v___x_869_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__6___closed__2, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__6___closed__2_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__6___closed__2);
if (v_isShared_868_ == 0)
{
lean_ctor_set(v___x_867_, 2, v___x_869_);
v___x_871_ = v___x_867_;
goto v_reusejp_870_;
}
else
{
lean_object* v_reuseFailAlloc_890_; 
v_reuseFailAlloc_890_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_890_, 0, v_name_864_);
lean_ctor_set(v_reuseFailAlloc_890_, 1, v_levelParams_865_);
lean_ctor_set(v_reuseFailAlloc_890_, 2, v___x_869_);
v___x_871_ = v_reuseFailAlloc_890_;
goto v_reusejp_870_;
}
v_reusejp_870_:
{
lean_object* v___x_873_; 
if (v_isShared_863_ == 0)
{
lean_ctor_set(v___x_862_, 0, v___x_871_);
v___x_873_ = v___x_862_;
goto v_reusejp_872_;
}
else
{
lean_object* v_reuseFailAlloc_889_; 
v_reuseFailAlloc_889_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_889_, 0, v___x_871_);
lean_ctor_set(v_reuseFailAlloc_889_, 1, v_value_859_);
lean_ctor_set(v_reuseFailAlloc_889_, 2, v_all_860_);
v___x_873_ = v_reuseFailAlloc_889_;
goto v_reusejp_872_;
}
v_reusejp_872_:
{
lean_object* v___x_875_; 
if (v_isShared_857_ == 0)
{
lean_ctor_set(v___x_856_, 0, v___x_873_);
v___x_875_ = v___x_856_;
goto v_reusejp_874_;
}
else
{
lean_object* v_reuseFailAlloc_888_; 
v_reuseFailAlloc_888_ = lean_alloc_ctor(2, 1, 0);
lean_ctor_set(v_reuseFailAlloc_888_, 0, v___x_873_);
v___x_875_ = v_reuseFailAlloc_888_;
goto v_reusejp_874_;
}
v_reusejp_874_:
{
lean_object* v___x_876_; lean_object* v___x_877_; lean_object* v___x_878_; lean_object* v___x_879_; 
v___x_876_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__6___closed__3));
lean_inc(v_a_843_);
v___x_877_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_a_843_, v___x_853_);
v___x_878_ = lean_string_append(v___x_876_, v___x_877_);
lean_dec_ref(v___x_877_);
v___x_879_ = l_out(v___x_878_);
if (lean_obj_tag(v___x_879_) == 0)
{
lean_dec_ref_known(v___x_879_, 1);
v_ci_845_ = v___x_875_;
goto v___jp_844_;
}
else
{
lean_object* v_a_880_; lean_object* v___x_882_; uint8_t v_isShared_883_; uint8_t v_isSharedCheck_887_; 
lean_dec_ref(v___x_875_);
lean_dec_ref(v_b_838_);
lean_dec_ref(v_a_834_);
v_a_880_ = lean_ctor_get(v___x_879_, 0);
v_isSharedCheck_887_ = !lean_is_exclusive(v___x_879_);
if (v_isSharedCheck_887_ == 0)
{
v___x_882_ = v___x_879_;
v_isShared_883_ = v_isSharedCheck_887_;
goto v_resetjp_881_;
}
else
{
lean_inc(v_a_880_);
lean_dec(v___x_879_);
v___x_882_ = lean_box(0);
v_isShared_883_ = v_isSharedCheck_887_;
goto v_resetjp_881_;
}
v_resetjp_881_:
{
lean_object* v___x_885_; 
if (v_isShared_883_ == 0)
{
v___x_885_ = v___x_882_;
goto v_reusejp_884_;
}
else
{
lean_object* v_reuseFailAlloc_886_; 
v_reuseFailAlloc_886_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_886_, 0, v_a_880_);
v___x_885_ = v_reuseFailAlloc_886_;
goto v_reusejp_884_;
}
v_reusejp_884_:
{
return v___x_885_;
}
}
}
}
}
}
}
}
}
}
case 1:
{
lean_object* v_val_895_; lean_object* v___x_897_; uint8_t v_isShared_898_; uint8_t v_isSharedCheck_937_; 
v_val_895_ = lean_ctor_get(v___y_851_, 0);
v_isSharedCheck_937_ = !lean_is_exclusive(v___y_851_);
if (v_isSharedCheck_937_ == 0)
{
v___x_897_ = v___y_851_;
v_isShared_898_ = v_isSharedCheck_937_;
goto v_resetjp_896_;
}
else
{
lean_inc(v_val_895_);
lean_dec(v___y_851_);
v___x_897_ = lean_box(0);
v_isShared_898_ = v_isSharedCheck_937_;
goto v_resetjp_896_;
}
v_resetjp_896_:
{
lean_object* v_toConstantVal_899_; lean_object* v_value_900_; lean_object* v_hints_901_; uint8_t v_safety_902_; lean_object* v_all_903_; lean_object* v___x_905_; uint8_t v_isShared_906_; uint8_t v_isSharedCheck_936_; 
v_toConstantVal_899_ = lean_ctor_get(v_val_895_, 0);
v_value_900_ = lean_ctor_get(v_val_895_, 1);
v_hints_901_ = lean_ctor_get(v_val_895_, 2);
v_safety_902_ = lean_ctor_get_uint8(v_val_895_, sizeof(void*)*4);
v_all_903_ = lean_ctor_get(v_val_895_, 3);
v_isSharedCheck_936_ = !lean_is_exclusive(v_val_895_);
if (v_isSharedCheck_936_ == 0)
{
v___x_905_ = v_val_895_;
v_isShared_906_ = v_isSharedCheck_936_;
goto v_resetjp_904_;
}
else
{
lean_inc(v_all_903_);
lean_inc(v_hints_901_);
lean_inc(v_value_900_);
lean_inc(v_toConstantVal_899_);
lean_dec(v_val_895_);
v___x_905_ = lean_box(0);
v_isShared_906_ = v_isSharedCheck_936_;
goto v_resetjp_904_;
}
v_resetjp_904_:
{
lean_object* v_name_907_; lean_object* v_levelParams_908_; lean_object* v___x_910_; uint8_t v_isShared_911_; uint8_t v_isSharedCheck_934_; 
v_name_907_ = lean_ctor_get(v_toConstantVal_899_, 0);
v_levelParams_908_ = lean_ctor_get(v_toConstantVal_899_, 1);
v_isSharedCheck_934_ = !lean_is_exclusive(v_toConstantVal_899_);
if (v_isSharedCheck_934_ == 0)
{
lean_object* v_unused_935_; 
v_unused_935_ = lean_ctor_get(v_toConstantVal_899_, 2);
lean_dec(v_unused_935_);
v___x_910_ = v_toConstantVal_899_;
v_isShared_911_ = v_isSharedCheck_934_;
goto v_resetjp_909_;
}
else
{
lean_inc(v_levelParams_908_);
lean_inc(v_name_907_);
lean_dec(v_toConstantVal_899_);
v___x_910_ = lean_box(0);
v_isShared_911_ = v_isSharedCheck_934_;
goto v_resetjp_909_;
}
v_resetjp_909_:
{
lean_object* v___x_912_; lean_object* v___x_914_; 
v___x_912_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__6___closed__2, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__6___closed__2_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__6___closed__2);
if (v_isShared_911_ == 0)
{
lean_ctor_set(v___x_910_, 2, v___x_912_);
v___x_914_ = v___x_910_;
goto v_reusejp_913_;
}
else
{
lean_object* v_reuseFailAlloc_933_; 
v_reuseFailAlloc_933_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v_reuseFailAlloc_933_, 0, v_name_907_);
lean_ctor_set(v_reuseFailAlloc_933_, 1, v_levelParams_908_);
lean_ctor_set(v_reuseFailAlloc_933_, 2, v___x_912_);
v___x_914_ = v_reuseFailAlloc_933_;
goto v_reusejp_913_;
}
v_reusejp_913_:
{
lean_object* v___x_916_; 
if (v_isShared_906_ == 0)
{
lean_ctor_set(v___x_905_, 0, v___x_914_);
v___x_916_ = v___x_905_;
goto v_reusejp_915_;
}
else
{
lean_object* v_reuseFailAlloc_932_; 
v_reuseFailAlloc_932_ = lean_alloc_ctor(0, 4, 1);
lean_ctor_set(v_reuseFailAlloc_932_, 0, v___x_914_);
lean_ctor_set(v_reuseFailAlloc_932_, 1, v_value_900_);
lean_ctor_set(v_reuseFailAlloc_932_, 2, v_hints_901_);
lean_ctor_set(v_reuseFailAlloc_932_, 3, v_all_903_);
lean_ctor_set_uint8(v_reuseFailAlloc_932_, sizeof(void*)*4, v_safety_902_);
v___x_916_ = v_reuseFailAlloc_932_;
goto v_reusejp_915_;
}
v_reusejp_915_:
{
lean_object* v___x_918_; 
if (v_isShared_898_ == 0)
{
lean_ctor_set(v___x_897_, 0, v___x_916_);
v___x_918_ = v___x_897_;
goto v_reusejp_917_;
}
else
{
lean_object* v_reuseFailAlloc_931_; 
v_reuseFailAlloc_931_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_931_, 0, v___x_916_);
v___x_918_ = v_reuseFailAlloc_931_;
goto v_reusejp_917_;
}
v_reusejp_917_:
{
lean_object* v___x_919_; lean_object* v___x_920_; lean_object* v___x_921_; lean_object* v___x_922_; 
v___x_919_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__6___closed__3));
lean_inc(v_a_843_);
v___x_920_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_a_843_, v___x_853_);
v___x_921_ = lean_string_append(v___x_919_, v___x_920_);
lean_dec_ref(v___x_920_);
v___x_922_ = l_out(v___x_921_);
if (lean_obj_tag(v___x_922_) == 0)
{
lean_dec_ref_known(v___x_922_, 1);
v_ci_845_ = v___x_918_;
goto v___jp_844_;
}
else
{
lean_object* v_a_923_; lean_object* v___x_925_; uint8_t v_isShared_926_; uint8_t v_isSharedCheck_930_; 
lean_dec_ref(v___x_918_);
lean_dec_ref(v_b_838_);
lean_dec_ref(v_a_834_);
v_a_923_ = lean_ctor_get(v___x_922_, 0);
v_isSharedCheck_930_ = !lean_is_exclusive(v___x_922_);
if (v_isSharedCheck_930_ == 0)
{
v___x_925_ = v___x_922_;
v_isShared_926_ = v_isSharedCheck_930_;
goto v_resetjp_924_;
}
else
{
lean_inc(v_a_923_);
lean_dec(v___x_922_);
v___x_925_ = lean_box(0);
v_isShared_926_ = v_isSharedCheck_930_;
goto v_resetjp_924_;
}
v_resetjp_924_:
{
lean_object* v___x_928_; 
if (v_isShared_926_ == 0)
{
v___x_928_ = v___x_925_;
goto v_reusejp_927_;
}
else
{
lean_object* v_reuseFailAlloc_929_; 
v_reuseFailAlloc_929_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_929_, 0, v_a_923_);
v___x_928_ = v_reuseFailAlloc_929_;
goto v_reusejp_927_;
}
v_reusejp_927_:
{
return v___x_928_;
}
}
}
}
}
}
}
}
}
}
default: 
{
v_ci_845_ = v___y_851_;
goto v___jp_844_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__6___boxed(lean_object* v___y_942_, lean_object* v_a_943_, lean_object* v_as_944_, lean_object* v_sz_945_, lean_object* v_i_946_, lean_object* v_b_947_, lean_object* v___y_948_){
_start:
{
size_t v_sz_boxed_949_; size_t v_i_boxed_950_; lean_object* v_res_951_; 
v_sz_boxed_949_ = lean_unbox_usize(v_sz_945_);
lean_dec(v_sz_945_);
v_i_boxed_950_ = lean_unbox_usize(v_i_946_);
lean_dec(v_i_946_);
v_res_951_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__6(v___y_942_, v_a_943_, v_as_944_, v_sz_boxed_949_, v_i_boxed_950_, v_b_947_);
lean_dec_ref(v_as_944_);
lean_dec(v___y_942_);
return v_res_951_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__7_spec__7___closed__0(void){
_start:
{
lean_object* v___x_952_; lean_object* v___x_953_; lean_object* v___x_954_; 
v___x_952_ = lean_box(0);
v___x_953_ = lean_unsigned_to_nat(16u);
v___x_954_ = lean_mk_array(v___x_953_, v___x_952_);
return v___x_954_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__7_spec__7___closed__1(void){
_start:
{
lean_object* v___x_955_; lean_object* v___x_956_; lean_object* v___x_957_; 
v___x_955_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__7_spec__7___closed__0, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__7_spec__7___closed__0_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__7_spec__7___closed__0);
v___x_956_ = lean_unsigned_to_nat(0u);
v___x_957_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_957_, 0, v___x_956_);
lean_ctor_set(v___x_957_, 1, v___x_955_);
return v___x_957_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__7_spec__7___closed__7___boxed__const__1(void){
_start:
{
uint32_t v___x_963_; lean_object* v___x_964_; 
v___x_963_ = 1;
v___x_964_ = lean_box_uint32(v___x_963_);
return v___x_964_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__7_spec__7___closed__7(void){
_start:
{
lean_object* v___x_965_; lean_object* v___x_966_; 
v___x_965_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__7_spec__7___closed__7___boxed__const__1;
v___x_966_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_966_, 0, v___x_965_);
return v___x_966_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__7_spec__7(lean_object* v_a_967_, lean_object* v___y_968_, lean_object* v_a_969_, lean_object* v_as_970_, size_t v_sz_971_, size_t v_i_972_, lean_object* v_b_973_){
_start:
{
lean_object* v_a_976_; uint8_t v___x_980_; 
v___x_980_ = lean_usize_dec_lt(v_i_972_, v_sz_971_);
if (v___x_980_ == 0)
{
lean_object* v___x_981_; 
lean_dec_ref(v_a_969_);
v___x_981_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_981_, 0, v_b_973_);
return v___x_981_;
}
else
{
lean_object* v_snd_982_; lean_object* v___x_984_; uint8_t v_isShared_985_; uint8_t v_isSharedCheck_1081_; 
v_snd_982_ = lean_ctor_get(v_b_973_, 1);
v_isSharedCheck_1081_ = !lean_is_exclusive(v_b_973_);
if (v_isSharedCheck_1081_ == 0)
{
lean_object* v_unused_1082_; 
v_unused_1082_ = lean_ctor_get(v_b_973_, 0);
lean_dec(v_unused_1082_);
v___x_984_ = v_b_973_;
v_isShared_985_ = v_isSharedCheck_1081_;
goto v_resetjp_983_;
}
else
{
lean_inc(v_snd_982_);
lean_dec(v_b_973_);
v___x_984_ = lean_box(0);
v_isShared_985_ = v_isSharedCheck_1081_;
goto v_resetjp_983_;
}
v_resetjp_983_:
{
lean_object* v_fst_986_; lean_object* v_snd_987_; lean_object* v___x_989_; uint8_t v_isShared_990_; uint8_t v_isSharedCheck_1080_; 
v_fst_986_ = lean_ctor_get(v_snd_982_, 0);
v_snd_987_ = lean_ctor_get(v_snd_982_, 1);
v_isSharedCheck_1080_ = !lean_is_exclusive(v_snd_982_);
if (v_isSharedCheck_1080_ == 0)
{
v___x_989_ = v_snd_982_;
v_isShared_990_ = v_isSharedCheck_1080_;
goto v_resetjp_988_;
}
else
{
lean_inc(v_snd_987_);
lean_inc(v_fst_986_);
lean_dec(v_snd_982_);
v___x_989_ = lean_box(0);
v_isShared_990_ = v_isSharedCheck_1080_;
goto v_resetjp_988_;
}
v_resetjp_988_:
{
lean_object* v___x_991_; lean_object* v_a_992_; lean_object* v___x_993_; 
v___x_991_ = lean_box(0);
v_a_992_ = lean_array_uget_borrowed(v_as_970_, v_i_972_);
v___x_993_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_EmitC_0__Lean_Compiler_LCNF_Arg_toCString_spec__0___redArg(v_a_967_, v_a_992_);
if (lean_obj_tag(v___x_993_) == 1)
{
lean_object* v_val_994_; lean_object* v___x_995_; lean_object* v___x_996_; size_t v_sz_997_; size_t v___x_998_; lean_object* v___x_999_; 
v_val_994_ = lean_ctor_get(v___x_993_, 0);
lean_inc(v_val_994_);
lean_dec_ref_known(v___x_993_, 1);
v___x_995_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__7_spec__7___closed__1, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__7_spec__7___closed__1_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__7_spec__7___closed__1);
v___x_996_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__7_spec__7___closed__2));
v_sz_997_ = lean_array_size(v_val_994_);
v___x_998_ = ((size_t)0ULL);
lean_inc_ref(v_a_969_);
v___x_999_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__6(v___y_968_, v_a_969_, v_val_994_, v_sz_997_, v___x_998_, v___x_995_);
if (lean_obj_tag(v___x_999_) == 0)
{
lean_object* v_a_1000_; lean_object* v___x_1001_; lean_object* v___x_1002_; 
v_a_1000_ = lean_ctor_get(v___x_999_, 0);
lean_inc(v_a_1000_);
lean_dec_ref_known(v___x_999_, 1);
v___x_1001_ = lean_io_mono_ms_now();
lean_inc(v_fst_986_);
v___x_1002_ = l_Lean_Kernel_Environment_replay(v_a_1000_, v_fst_986_);
lean_dec(v_a_1000_);
if (lean_obj_tag(v___x_1002_) == 0)
{
lean_object* v_a_1003_; lean_object* v___x_1004_; lean_object* v___x_1005_; lean_object* v___x_1006_; lean_object* v___x_1007_; lean_object* v___x_1008_; lean_object* v___x_1009_; lean_object* v___x_1010_; lean_object* v___x_1011_; lean_object* v___x_1012_; lean_object* v___x_1013_; lean_object* v___x_1014_; lean_object* v___x_1015_; lean_object* v___x_1016_; lean_object* v___x_1017_; lean_object* v___x_1018_; lean_object* v___x_1019_; lean_object* v___x_1020_; 
lean_dec(v_fst_986_);
v_a_1003_ = lean_ctor_get(v___x_1002_, 0);
lean_inc(v_a_1003_);
lean_dec_ref_known(v___x_1002_, 1);
v___x_1004_ = lean_array_get_size(v_val_994_);
lean_dec(v_val_994_);
v___x_1005_ = lean_nat_add(v_snd_987_, v___x_1004_);
lean_dec(v_snd_987_);
v___x_1006_ = lean_io_mono_ms_now();
v___x_1007_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__7_spec__7___closed__3));
lean_inc(v_a_992_);
v___x_1008_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_a_992_, v___x_980_);
v___x_1009_ = lean_string_append(v___x_1007_, v___x_1008_);
lean_dec_ref(v___x_1008_);
v___x_1010_ = lean_string_append(v___x_1009_, v___x_996_);
v___x_1011_ = l_Nat_reprFast(v___x_1004_);
v___x_1012_ = lean_string_append(v___x_1010_, v___x_1011_);
lean_dec_ref(v___x_1011_);
v___x_1013_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__7_spec__7___closed__4));
v___x_1014_ = lean_string_append(v___x_1012_, v___x_1013_);
v___x_1015_ = lean_nat_sub(v___x_1006_, v___x_1001_);
lean_dec(v___x_1001_);
lean_dec(v___x_1006_);
v___x_1016_ = l_Nat_reprFast(v___x_1015_);
v___x_1017_ = lean_string_append(v___x_1014_, v___x_1016_);
lean_dec_ref(v___x_1016_);
v___x_1018_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__7_spec__7___closed__5));
v___x_1019_ = lean_string_append(v___x_1017_, v___x_1018_);
v___x_1020_ = l_out(v___x_1019_);
if (lean_obj_tag(v___x_1020_) == 0)
{
lean_object* v___x_1022_; 
lean_dec_ref_known(v___x_1020_, 1);
if (v_isShared_990_ == 0)
{
lean_ctor_set(v___x_989_, 1, v___x_1005_);
lean_ctor_set(v___x_989_, 0, v_a_1003_);
v___x_1022_ = v___x_989_;
goto v_reusejp_1021_;
}
else
{
lean_object* v_reuseFailAlloc_1026_; 
v_reuseFailAlloc_1026_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1026_, 0, v_a_1003_);
lean_ctor_set(v_reuseFailAlloc_1026_, 1, v___x_1005_);
v___x_1022_ = v_reuseFailAlloc_1026_;
goto v_reusejp_1021_;
}
v_reusejp_1021_:
{
lean_object* v___x_1024_; 
if (v_isShared_985_ == 0)
{
lean_ctor_set(v___x_984_, 1, v___x_1022_);
lean_ctor_set(v___x_984_, 0, v___x_991_);
v___x_1024_ = v___x_984_;
goto v_reusejp_1023_;
}
else
{
lean_object* v_reuseFailAlloc_1025_; 
v_reuseFailAlloc_1025_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1025_, 0, v___x_991_);
lean_ctor_set(v_reuseFailAlloc_1025_, 1, v___x_1022_);
v___x_1024_ = v_reuseFailAlloc_1025_;
goto v_reusejp_1023_;
}
v_reusejp_1023_:
{
v_a_976_ = v___x_1024_;
goto v___jp_975_;
}
}
}
else
{
lean_object* v_a_1027_; lean_object* v___x_1029_; uint8_t v_isShared_1030_; uint8_t v_isSharedCheck_1034_; 
lean_dec(v___x_1005_);
lean_dec(v_a_1003_);
lean_del_object(v___x_989_);
lean_del_object(v___x_984_);
lean_dec_ref(v_a_969_);
v_a_1027_ = lean_ctor_get(v___x_1020_, 0);
v_isSharedCheck_1034_ = !lean_is_exclusive(v___x_1020_);
if (v_isSharedCheck_1034_ == 0)
{
v___x_1029_ = v___x_1020_;
v_isShared_1030_ = v_isSharedCheck_1034_;
goto v_resetjp_1028_;
}
else
{
lean_inc(v_a_1027_);
lean_dec(v___x_1020_);
v___x_1029_ = lean_box(0);
v_isShared_1030_ = v_isSharedCheck_1034_;
goto v_resetjp_1028_;
}
v_resetjp_1028_:
{
lean_object* v___x_1032_; 
if (v_isShared_1030_ == 0)
{
v___x_1032_ = v___x_1029_;
goto v_reusejp_1031_;
}
else
{
lean_object* v_reuseFailAlloc_1033_; 
v_reuseFailAlloc_1033_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1033_, 0, v_a_1027_);
v___x_1032_ = v_reuseFailAlloc_1033_;
goto v_reusejp_1031_;
}
v_reusejp_1031_:
{
return v___x_1032_;
}
}
}
}
else
{
lean_object* v_a_1035_; lean_object* v___x_1036_; lean_object* v___x_1037_; lean_object* v___x_1038_; lean_object* v___x_1039_; lean_object* v___x_1040_; lean_object* v___x_1041_; lean_object* v___x_1042_; 
lean_dec(v___x_1001_);
lean_dec(v_val_994_);
lean_dec_ref(v_a_969_);
v_a_1035_ = lean_ctor_get(v___x_1002_, 0);
lean_inc(v_a_1035_);
lean_dec_ref_known(v___x_1002_, 1);
v___x_1036_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__7_spec__7___closed__6));
lean_inc(v_a_992_);
v___x_1037_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_a_992_, v___x_980_);
v___x_1038_ = lean_string_append(v___x_1036_, v___x_1037_);
lean_dec_ref(v___x_1037_);
v___x_1039_ = lean_string_append(v___x_1038_, v___x_996_);
v___x_1040_ = lean_io_error_to_string(v_a_1035_);
v___x_1041_ = lean_string_append(v___x_1039_, v___x_1040_);
lean_dec_ref(v___x_1040_);
v___x_1042_ = l_out(v___x_1041_);
if (lean_obj_tag(v___x_1042_) == 0)
{
lean_object* v___x_1044_; uint8_t v_isShared_1045_; uint8_t v_isSharedCheck_1056_; 
v_isSharedCheck_1056_ = !lean_is_exclusive(v___x_1042_);
if (v_isSharedCheck_1056_ == 0)
{
lean_object* v_unused_1057_; 
v_unused_1057_ = lean_ctor_get(v___x_1042_, 0);
lean_dec(v_unused_1057_);
v___x_1044_ = v___x_1042_;
v_isShared_1045_ = v_isSharedCheck_1056_;
goto v_resetjp_1043_;
}
else
{
lean_dec(v___x_1042_);
v___x_1044_ = lean_box(0);
v_isShared_1045_ = v_isSharedCheck_1056_;
goto v_resetjp_1043_;
}
v_resetjp_1043_:
{
lean_object* v___x_1046_; lean_object* v___x_1048_; 
v___x_1046_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__7_spec__7___closed__7, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__7_spec__7___closed__7_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__7_spec__7___closed__7);
if (v_isShared_990_ == 0)
{
v___x_1048_ = v___x_989_;
goto v_reusejp_1047_;
}
else
{
lean_object* v_reuseFailAlloc_1055_; 
v_reuseFailAlloc_1055_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1055_, 0, v_fst_986_);
lean_ctor_set(v_reuseFailAlloc_1055_, 1, v_snd_987_);
v___x_1048_ = v_reuseFailAlloc_1055_;
goto v_reusejp_1047_;
}
v_reusejp_1047_:
{
lean_object* v___x_1050_; 
if (v_isShared_985_ == 0)
{
lean_ctor_set(v___x_984_, 1, v___x_1048_);
lean_ctor_set(v___x_984_, 0, v___x_1046_);
v___x_1050_ = v___x_984_;
goto v_reusejp_1049_;
}
else
{
lean_object* v_reuseFailAlloc_1054_; 
v_reuseFailAlloc_1054_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1054_, 0, v___x_1046_);
lean_ctor_set(v_reuseFailAlloc_1054_, 1, v___x_1048_);
v___x_1050_ = v_reuseFailAlloc_1054_;
goto v_reusejp_1049_;
}
v_reusejp_1049_:
{
lean_object* v___x_1052_; 
if (v_isShared_1045_ == 0)
{
lean_ctor_set(v___x_1044_, 0, v___x_1050_);
v___x_1052_ = v___x_1044_;
goto v_reusejp_1051_;
}
else
{
lean_object* v_reuseFailAlloc_1053_; 
v_reuseFailAlloc_1053_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1053_, 0, v___x_1050_);
v___x_1052_ = v_reuseFailAlloc_1053_;
goto v_reusejp_1051_;
}
v_reusejp_1051_:
{
return v___x_1052_;
}
}
}
}
}
else
{
lean_object* v_a_1058_; lean_object* v___x_1060_; uint8_t v_isShared_1061_; uint8_t v_isSharedCheck_1065_; 
lean_del_object(v___x_989_);
lean_dec(v_snd_987_);
lean_dec(v_fst_986_);
lean_del_object(v___x_984_);
v_a_1058_ = lean_ctor_get(v___x_1042_, 0);
v_isSharedCheck_1065_ = !lean_is_exclusive(v___x_1042_);
if (v_isSharedCheck_1065_ == 0)
{
v___x_1060_ = v___x_1042_;
v_isShared_1061_ = v_isSharedCheck_1065_;
goto v_resetjp_1059_;
}
else
{
lean_inc(v_a_1058_);
lean_dec(v___x_1042_);
v___x_1060_ = lean_box(0);
v_isShared_1061_ = v_isSharedCheck_1065_;
goto v_resetjp_1059_;
}
v_resetjp_1059_:
{
lean_object* v___x_1063_; 
if (v_isShared_1061_ == 0)
{
v___x_1063_ = v___x_1060_;
goto v_reusejp_1062_;
}
else
{
lean_object* v_reuseFailAlloc_1064_; 
v_reuseFailAlloc_1064_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1064_, 0, v_a_1058_);
v___x_1063_ = v_reuseFailAlloc_1064_;
goto v_reusejp_1062_;
}
v_reusejp_1062_:
{
return v___x_1063_;
}
}
}
}
}
else
{
lean_object* v_a_1066_; lean_object* v___x_1068_; uint8_t v_isShared_1069_; uint8_t v_isSharedCheck_1073_; 
lean_dec(v_val_994_);
lean_del_object(v___x_989_);
lean_dec(v_snd_987_);
lean_dec(v_fst_986_);
lean_del_object(v___x_984_);
lean_dec_ref(v_a_969_);
v_a_1066_ = lean_ctor_get(v___x_999_, 0);
v_isSharedCheck_1073_ = !lean_is_exclusive(v___x_999_);
if (v_isSharedCheck_1073_ == 0)
{
v___x_1068_ = v___x_999_;
v_isShared_1069_ = v_isSharedCheck_1073_;
goto v_resetjp_1067_;
}
else
{
lean_inc(v_a_1066_);
lean_dec(v___x_999_);
v___x_1068_ = lean_box(0);
v_isShared_1069_ = v_isSharedCheck_1073_;
goto v_resetjp_1067_;
}
v_resetjp_1067_:
{
lean_object* v___x_1071_; 
if (v_isShared_1069_ == 0)
{
v___x_1071_ = v___x_1068_;
goto v_reusejp_1070_;
}
else
{
lean_object* v_reuseFailAlloc_1072_; 
v_reuseFailAlloc_1072_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1072_, 0, v_a_1066_);
v___x_1071_ = v_reuseFailAlloc_1072_;
goto v_reusejp_1070_;
}
v_reusejp_1070_:
{
return v___x_1071_;
}
}
}
}
else
{
lean_object* v___x_1075_; 
lean_dec(v___x_993_);
if (v_isShared_990_ == 0)
{
v___x_1075_ = v___x_989_;
goto v_reusejp_1074_;
}
else
{
lean_object* v_reuseFailAlloc_1079_; 
v_reuseFailAlloc_1079_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1079_, 0, v_fst_986_);
lean_ctor_set(v_reuseFailAlloc_1079_, 1, v_snd_987_);
v___x_1075_ = v_reuseFailAlloc_1079_;
goto v_reusejp_1074_;
}
v_reusejp_1074_:
{
lean_object* v___x_1077_; 
if (v_isShared_985_ == 0)
{
lean_ctor_set(v___x_984_, 1, v___x_1075_);
lean_ctor_set(v___x_984_, 0, v___x_991_);
v___x_1077_ = v___x_984_;
goto v_reusejp_1076_;
}
else
{
lean_object* v_reuseFailAlloc_1078_; 
v_reuseFailAlloc_1078_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1078_, 0, v___x_991_);
lean_ctor_set(v_reuseFailAlloc_1078_, 1, v___x_1075_);
v___x_1077_ = v_reuseFailAlloc_1078_;
goto v_reusejp_1076_;
}
v_reusejp_1076_:
{
v_a_976_ = v___x_1077_;
goto v___jp_975_;
}
}
}
}
}
}
v___jp_975_:
{
size_t v___x_977_; size_t v___x_978_; 
v___x_977_ = ((size_t)1ULL);
v___x_978_ = lean_usize_add(v_i_972_, v___x_977_);
v_i_972_ = v___x_978_;
v_b_973_ = v_a_976_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__7_spec__7___boxed(lean_object* v_a_1083_, lean_object* v___y_1084_, lean_object* v_a_1085_, lean_object* v_as_1086_, lean_object* v_sz_1087_, lean_object* v_i_1088_, lean_object* v_b_1089_, lean_object* v___y_1090_){
_start:
{
size_t v_sz_boxed_1091_; size_t v_i_boxed_1092_; lean_object* v_res_1093_; 
v_sz_boxed_1091_ = lean_unbox_usize(v_sz_1087_);
lean_dec(v_sz_1087_);
v_i_boxed_1092_ = lean_unbox_usize(v_i_1088_);
lean_dec(v_i_1088_);
v_res_1093_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__7_spec__7(v_a_1083_, v___y_1084_, v_a_1085_, v_as_1086_, v_sz_boxed_1091_, v_i_boxed_1092_, v_b_1089_);
lean_dec_ref(v_as_1086_);
lean_dec(v___y_1084_);
lean_dec_ref(v_a_1083_);
return v_res_1093_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__7(lean_object* v_a_1094_, lean_object* v___y_1095_, lean_object* v_a_1096_, lean_object* v_as_1097_, size_t v_sz_1098_, size_t v_i_1099_, lean_object* v_b_1100_){
_start:
{
lean_object* v_a_1103_; uint8_t v___x_1107_; 
v___x_1107_ = lean_usize_dec_lt(v_i_1099_, v_sz_1098_);
if (v___x_1107_ == 0)
{
lean_object* v___x_1108_; 
lean_dec_ref(v_a_1096_);
v___x_1108_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1108_, 0, v_b_1100_);
return v___x_1108_;
}
else
{
lean_object* v_snd_1109_; lean_object* v___x_1111_; uint8_t v_isShared_1112_; uint8_t v_isSharedCheck_1208_; 
v_snd_1109_ = lean_ctor_get(v_b_1100_, 1);
v_isSharedCheck_1208_ = !lean_is_exclusive(v_b_1100_);
if (v_isSharedCheck_1208_ == 0)
{
lean_object* v_unused_1209_; 
v_unused_1209_ = lean_ctor_get(v_b_1100_, 0);
lean_dec(v_unused_1209_);
v___x_1111_ = v_b_1100_;
v_isShared_1112_ = v_isSharedCheck_1208_;
goto v_resetjp_1110_;
}
else
{
lean_inc(v_snd_1109_);
lean_dec(v_b_1100_);
v___x_1111_ = lean_box(0);
v_isShared_1112_ = v_isSharedCheck_1208_;
goto v_resetjp_1110_;
}
v_resetjp_1110_:
{
lean_object* v_fst_1113_; lean_object* v_snd_1114_; lean_object* v___x_1116_; uint8_t v_isShared_1117_; uint8_t v_isSharedCheck_1207_; 
v_fst_1113_ = lean_ctor_get(v_snd_1109_, 0);
v_snd_1114_ = lean_ctor_get(v_snd_1109_, 1);
v_isSharedCheck_1207_ = !lean_is_exclusive(v_snd_1109_);
if (v_isSharedCheck_1207_ == 0)
{
v___x_1116_ = v_snd_1109_;
v_isShared_1117_ = v_isSharedCheck_1207_;
goto v_resetjp_1115_;
}
else
{
lean_inc(v_snd_1114_);
lean_inc(v_fst_1113_);
lean_dec(v_snd_1109_);
v___x_1116_ = lean_box(0);
v_isShared_1117_ = v_isSharedCheck_1207_;
goto v_resetjp_1115_;
}
v_resetjp_1115_:
{
lean_object* v___x_1118_; lean_object* v_a_1119_; lean_object* v___x_1120_; 
v___x_1118_ = lean_box(0);
v_a_1119_ = lean_array_uget_borrowed(v_as_1097_, v_i_1099_);
v___x_1120_ = l_Std_DHashMap_Internal_Raw_u2080_Const_get_x3f___at___00__private_Lean_Compiler_LCNF_EmitC_0__Lean_Compiler_LCNF_Arg_toCString_spec__0___redArg(v_a_1094_, v_a_1119_);
if (lean_obj_tag(v___x_1120_) == 1)
{
lean_object* v_val_1121_; lean_object* v___x_1122_; lean_object* v___x_1123_; size_t v_sz_1124_; size_t v___x_1125_; lean_object* v___x_1126_; 
v_val_1121_ = lean_ctor_get(v___x_1120_, 0);
lean_inc(v_val_1121_);
lean_dec_ref_known(v___x_1120_, 1);
v___x_1122_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__7_spec__7___closed__1, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__7_spec__7___closed__1_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__7_spec__7___closed__1);
v___x_1123_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__7_spec__7___closed__2));
v_sz_1124_ = lean_array_size(v_val_1121_);
v___x_1125_ = ((size_t)0ULL);
lean_inc_ref(v_a_1096_);
v___x_1126_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__6(v___y_1095_, v_a_1096_, v_val_1121_, v_sz_1124_, v___x_1125_, v___x_1122_);
if (lean_obj_tag(v___x_1126_) == 0)
{
lean_object* v_a_1127_; lean_object* v___x_1128_; lean_object* v___x_1129_; 
v_a_1127_ = lean_ctor_get(v___x_1126_, 0);
lean_inc(v_a_1127_);
lean_dec_ref_known(v___x_1126_, 1);
v___x_1128_ = lean_io_mono_ms_now();
lean_inc(v_fst_1113_);
v___x_1129_ = l_Lean_Kernel_Environment_replay(v_a_1127_, v_fst_1113_);
lean_dec(v_a_1127_);
if (lean_obj_tag(v___x_1129_) == 0)
{
lean_object* v_a_1130_; lean_object* v___x_1131_; lean_object* v___x_1132_; lean_object* v___x_1133_; lean_object* v___x_1134_; lean_object* v___x_1135_; lean_object* v___x_1136_; lean_object* v___x_1137_; lean_object* v___x_1138_; lean_object* v___x_1139_; lean_object* v___x_1140_; lean_object* v___x_1141_; lean_object* v___x_1142_; lean_object* v___x_1143_; lean_object* v___x_1144_; lean_object* v___x_1145_; lean_object* v___x_1146_; lean_object* v___x_1147_; 
lean_dec(v_fst_1113_);
v_a_1130_ = lean_ctor_get(v___x_1129_, 0);
lean_inc(v_a_1130_);
lean_dec_ref_known(v___x_1129_, 1);
v___x_1131_ = lean_array_get_size(v_val_1121_);
lean_dec(v_val_1121_);
v___x_1132_ = lean_nat_add(v_snd_1114_, v___x_1131_);
lean_dec(v_snd_1114_);
v___x_1133_ = lean_io_mono_ms_now();
v___x_1134_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__7_spec__7___closed__3));
lean_inc(v_a_1119_);
v___x_1135_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_a_1119_, v___x_1107_);
v___x_1136_ = lean_string_append(v___x_1134_, v___x_1135_);
lean_dec_ref(v___x_1135_);
v___x_1137_ = lean_string_append(v___x_1136_, v___x_1123_);
v___x_1138_ = l_Nat_reprFast(v___x_1131_);
v___x_1139_ = lean_string_append(v___x_1137_, v___x_1138_);
lean_dec_ref(v___x_1138_);
v___x_1140_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__7_spec__7___closed__4));
v___x_1141_ = lean_string_append(v___x_1139_, v___x_1140_);
v___x_1142_ = lean_nat_sub(v___x_1133_, v___x_1128_);
lean_dec(v___x_1128_);
lean_dec(v___x_1133_);
v___x_1143_ = l_Nat_reprFast(v___x_1142_);
v___x_1144_ = lean_string_append(v___x_1141_, v___x_1143_);
lean_dec_ref(v___x_1143_);
v___x_1145_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__7_spec__7___closed__5));
v___x_1146_ = lean_string_append(v___x_1144_, v___x_1145_);
v___x_1147_ = l_out(v___x_1146_);
if (lean_obj_tag(v___x_1147_) == 0)
{
lean_object* v___x_1149_; 
lean_dec_ref_known(v___x_1147_, 1);
if (v_isShared_1117_ == 0)
{
lean_ctor_set(v___x_1116_, 1, v___x_1132_);
lean_ctor_set(v___x_1116_, 0, v_a_1130_);
v___x_1149_ = v___x_1116_;
goto v_reusejp_1148_;
}
else
{
lean_object* v_reuseFailAlloc_1153_; 
v_reuseFailAlloc_1153_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1153_, 0, v_a_1130_);
lean_ctor_set(v_reuseFailAlloc_1153_, 1, v___x_1132_);
v___x_1149_ = v_reuseFailAlloc_1153_;
goto v_reusejp_1148_;
}
v_reusejp_1148_:
{
lean_object* v___x_1151_; 
if (v_isShared_1112_ == 0)
{
lean_ctor_set(v___x_1111_, 1, v___x_1149_);
lean_ctor_set(v___x_1111_, 0, v___x_1118_);
v___x_1151_ = v___x_1111_;
goto v_reusejp_1150_;
}
else
{
lean_object* v_reuseFailAlloc_1152_; 
v_reuseFailAlloc_1152_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1152_, 0, v___x_1118_);
lean_ctor_set(v_reuseFailAlloc_1152_, 1, v___x_1149_);
v___x_1151_ = v_reuseFailAlloc_1152_;
goto v_reusejp_1150_;
}
v_reusejp_1150_:
{
v_a_1103_ = v___x_1151_;
goto v___jp_1102_;
}
}
}
else
{
lean_object* v_a_1154_; lean_object* v___x_1156_; uint8_t v_isShared_1157_; uint8_t v_isSharedCheck_1161_; 
lean_dec(v___x_1132_);
lean_dec(v_a_1130_);
lean_del_object(v___x_1116_);
lean_del_object(v___x_1111_);
lean_dec_ref(v_a_1096_);
v_a_1154_ = lean_ctor_get(v___x_1147_, 0);
v_isSharedCheck_1161_ = !lean_is_exclusive(v___x_1147_);
if (v_isSharedCheck_1161_ == 0)
{
v___x_1156_ = v___x_1147_;
v_isShared_1157_ = v_isSharedCheck_1161_;
goto v_resetjp_1155_;
}
else
{
lean_inc(v_a_1154_);
lean_dec(v___x_1147_);
v___x_1156_ = lean_box(0);
v_isShared_1157_ = v_isSharedCheck_1161_;
goto v_resetjp_1155_;
}
v_resetjp_1155_:
{
lean_object* v___x_1159_; 
if (v_isShared_1157_ == 0)
{
v___x_1159_ = v___x_1156_;
goto v_reusejp_1158_;
}
else
{
lean_object* v_reuseFailAlloc_1160_; 
v_reuseFailAlloc_1160_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1160_, 0, v_a_1154_);
v___x_1159_ = v_reuseFailAlloc_1160_;
goto v_reusejp_1158_;
}
v_reusejp_1158_:
{
return v___x_1159_;
}
}
}
}
else
{
lean_object* v_a_1162_; lean_object* v___x_1163_; lean_object* v___x_1164_; lean_object* v___x_1165_; lean_object* v___x_1166_; lean_object* v___x_1167_; lean_object* v___x_1168_; lean_object* v___x_1169_; 
lean_dec(v___x_1128_);
lean_dec(v_val_1121_);
lean_dec_ref(v_a_1096_);
v_a_1162_ = lean_ctor_get(v___x_1129_, 0);
lean_inc(v_a_1162_);
lean_dec_ref_known(v___x_1129_, 1);
v___x_1163_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__7_spec__7___closed__6));
lean_inc(v_a_1119_);
v___x_1164_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v_a_1119_, v___x_1107_);
v___x_1165_ = lean_string_append(v___x_1163_, v___x_1164_);
lean_dec_ref(v___x_1164_);
v___x_1166_ = lean_string_append(v___x_1165_, v___x_1123_);
v___x_1167_ = lean_io_error_to_string(v_a_1162_);
v___x_1168_ = lean_string_append(v___x_1166_, v___x_1167_);
lean_dec_ref(v___x_1167_);
v___x_1169_ = l_out(v___x_1168_);
if (lean_obj_tag(v___x_1169_) == 0)
{
lean_object* v___x_1171_; uint8_t v_isShared_1172_; uint8_t v_isSharedCheck_1183_; 
v_isSharedCheck_1183_ = !lean_is_exclusive(v___x_1169_);
if (v_isSharedCheck_1183_ == 0)
{
lean_object* v_unused_1184_; 
v_unused_1184_ = lean_ctor_get(v___x_1169_, 0);
lean_dec(v_unused_1184_);
v___x_1171_ = v___x_1169_;
v_isShared_1172_ = v_isSharedCheck_1183_;
goto v_resetjp_1170_;
}
else
{
lean_dec(v___x_1169_);
v___x_1171_ = lean_box(0);
v_isShared_1172_ = v_isSharedCheck_1183_;
goto v_resetjp_1170_;
}
v_resetjp_1170_:
{
lean_object* v___x_1173_; lean_object* v___x_1175_; 
v___x_1173_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__7_spec__7___closed__7, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__7_spec__7___closed__7_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__7_spec__7___closed__7);
if (v_isShared_1117_ == 0)
{
v___x_1175_ = v___x_1116_;
goto v_reusejp_1174_;
}
else
{
lean_object* v_reuseFailAlloc_1182_; 
v_reuseFailAlloc_1182_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1182_, 0, v_fst_1113_);
lean_ctor_set(v_reuseFailAlloc_1182_, 1, v_snd_1114_);
v___x_1175_ = v_reuseFailAlloc_1182_;
goto v_reusejp_1174_;
}
v_reusejp_1174_:
{
lean_object* v___x_1177_; 
if (v_isShared_1112_ == 0)
{
lean_ctor_set(v___x_1111_, 1, v___x_1175_);
lean_ctor_set(v___x_1111_, 0, v___x_1173_);
v___x_1177_ = v___x_1111_;
goto v_reusejp_1176_;
}
else
{
lean_object* v_reuseFailAlloc_1181_; 
v_reuseFailAlloc_1181_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1181_, 0, v___x_1173_);
lean_ctor_set(v_reuseFailAlloc_1181_, 1, v___x_1175_);
v___x_1177_ = v_reuseFailAlloc_1181_;
goto v_reusejp_1176_;
}
v_reusejp_1176_:
{
lean_object* v___x_1179_; 
if (v_isShared_1172_ == 0)
{
lean_ctor_set(v___x_1171_, 0, v___x_1177_);
v___x_1179_ = v___x_1171_;
goto v_reusejp_1178_;
}
else
{
lean_object* v_reuseFailAlloc_1180_; 
v_reuseFailAlloc_1180_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1180_, 0, v___x_1177_);
v___x_1179_ = v_reuseFailAlloc_1180_;
goto v_reusejp_1178_;
}
v_reusejp_1178_:
{
return v___x_1179_;
}
}
}
}
}
else
{
lean_object* v_a_1185_; lean_object* v___x_1187_; uint8_t v_isShared_1188_; uint8_t v_isSharedCheck_1192_; 
lean_del_object(v___x_1116_);
lean_dec(v_snd_1114_);
lean_dec(v_fst_1113_);
lean_del_object(v___x_1111_);
v_a_1185_ = lean_ctor_get(v___x_1169_, 0);
v_isSharedCheck_1192_ = !lean_is_exclusive(v___x_1169_);
if (v_isSharedCheck_1192_ == 0)
{
v___x_1187_ = v___x_1169_;
v_isShared_1188_ = v_isSharedCheck_1192_;
goto v_resetjp_1186_;
}
else
{
lean_inc(v_a_1185_);
lean_dec(v___x_1169_);
v___x_1187_ = lean_box(0);
v_isShared_1188_ = v_isSharedCheck_1192_;
goto v_resetjp_1186_;
}
v_resetjp_1186_:
{
lean_object* v___x_1190_; 
if (v_isShared_1188_ == 0)
{
v___x_1190_ = v___x_1187_;
goto v_reusejp_1189_;
}
else
{
lean_object* v_reuseFailAlloc_1191_; 
v_reuseFailAlloc_1191_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1191_, 0, v_a_1185_);
v___x_1190_ = v_reuseFailAlloc_1191_;
goto v_reusejp_1189_;
}
v_reusejp_1189_:
{
return v___x_1190_;
}
}
}
}
}
else
{
lean_object* v_a_1193_; lean_object* v___x_1195_; uint8_t v_isShared_1196_; uint8_t v_isSharedCheck_1200_; 
lean_dec(v_val_1121_);
lean_del_object(v___x_1116_);
lean_dec(v_snd_1114_);
lean_dec(v_fst_1113_);
lean_del_object(v___x_1111_);
lean_dec_ref(v_a_1096_);
v_a_1193_ = lean_ctor_get(v___x_1126_, 0);
v_isSharedCheck_1200_ = !lean_is_exclusive(v___x_1126_);
if (v_isSharedCheck_1200_ == 0)
{
v___x_1195_ = v___x_1126_;
v_isShared_1196_ = v_isSharedCheck_1200_;
goto v_resetjp_1194_;
}
else
{
lean_inc(v_a_1193_);
lean_dec(v___x_1126_);
v___x_1195_ = lean_box(0);
v_isShared_1196_ = v_isSharedCheck_1200_;
goto v_resetjp_1194_;
}
v_resetjp_1194_:
{
lean_object* v___x_1198_; 
if (v_isShared_1196_ == 0)
{
v___x_1198_ = v___x_1195_;
goto v_reusejp_1197_;
}
else
{
lean_object* v_reuseFailAlloc_1199_; 
v_reuseFailAlloc_1199_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1199_, 0, v_a_1193_);
v___x_1198_ = v_reuseFailAlloc_1199_;
goto v_reusejp_1197_;
}
v_reusejp_1197_:
{
return v___x_1198_;
}
}
}
}
else
{
lean_object* v___x_1202_; 
lean_dec(v___x_1120_);
if (v_isShared_1117_ == 0)
{
v___x_1202_ = v___x_1116_;
goto v_reusejp_1201_;
}
else
{
lean_object* v_reuseFailAlloc_1206_; 
v_reuseFailAlloc_1206_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1206_, 0, v_fst_1113_);
lean_ctor_set(v_reuseFailAlloc_1206_, 1, v_snd_1114_);
v___x_1202_ = v_reuseFailAlloc_1206_;
goto v_reusejp_1201_;
}
v_reusejp_1201_:
{
lean_object* v___x_1204_; 
if (v_isShared_1112_ == 0)
{
lean_ctor_set(v___x_1111_, 1, v___x_1202_);
lean_ctor_set(v___x_1111_, 0, v___x_1118_);
v___x_1204_ = v___x_1111_;
goto v_reusejp_1203_;
}
else
{
lean_object* v_reuseFailAlloc_1205_; 
v_reuseFailAlloc_1205_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1205_, 0, v___x_1118_);
lean_ctor_set(v_reuseFailAlloc_1205_, 1, v___x_1202_);
v___x_1204_ = v_reuseFailAlloc_1205_;
goto v_reusejp_1203_;
}
v_reusejp_1203_:
{
v_a_1103_ = v___x_1204_;
goto v___jp_1102_;
}
}
}
}
}
}
v___jp_1102_:
{
size_t v___x_1104_; size_t v___x_1105_; lean_object* v___x_1106_; 
v___x_1104_ = ((size_t)1ULL);
v___x_1105_ = lean_usize_add(v_i_1099_, v___x_1104_);
v___x_1106_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__7_spec__7(v_a_1094_, v___y_1095_, v_a_1096_, v_as_1097_, v_sz_1098_, v___x_1105_, v_a_1103_);
return v___x_1106_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__7___boxed(lean_object* v_a_1210_, lean_object* v___y_1211_, lean_object* v_a_1212_, lean_object* v_as_1213_, lean_object* v_sz_1214_, lean_object* v_i_1215_, lean_object* v_b_1216_, lean_object* v___y_1217_){
_start:
{
size_t v_sz_boxed_1218_; size_t v_i_boxed_1219_; lean_object* v_res_1220_; 
v_sz_boxed_1218_ = lean_unbox_usize(v_sz_1214_);
lean_dec(v_sz_1214_);
v_i_boxed_1219_ = lean_unbox_usize(v_i_1215_);
lean_dec(v_i_1215_);
v_res_1220_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__7(v_a_1210_, v___y_1211_, v_a_1212_, v_as_1213_, v_sz_boxed_1218_, v_i_boxed_1219_, v_b_1216_);
lean_dec_ref(v_as_1213_);
lean_dec(v___y_1211_);
lean_dec_ref(v_a_1210_);
return v_res_1220_;
}
}
static lean_object* _init_l_main___closed__25(void){
_start:
{
uint8_t v___x_1260_; lean_object* v___x_1261_; lean_object* v___x_1262_; 
v___x_1260_ = 1;
v___x_1261_ = ((lean_object*)(l_main___closed__22));
v___x_1262_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_1261_, v___x_1260_);
return v___x_1262_;
}
}
static lean_object* _init_l_main___closed__26(void){
_start:
{
lean_object* v___x_1263_; lean_object* v___x_1264_; lean_object* v___x_1265_; 
v___x_1263_ = lean_obj_once(&l_main___closed__25, &l_main___closed__25_once, _init_l_main___closed__25);
v___x_1264_ = ((lean_object*)(l_main___closed__24));
v___x_1265_ = lean_string_append(v___x_1264_, v___x_1263_);
return v___x_1265_;
}
}
static lean_object* _init_l_main___closed__27(void){
_start:
{
lean_object* v___x_1266_; lean_object* v___x_1267_; lean_object* v___x_1268_; 
v___x_1266_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__7_spec__7___closed__2));
v___x_1267_ = lean_obj_once(&l_main___closed__26, &l_main___closed__26_once, _init_l_main___closed__26);
v___x_1268_ = lean_string_append(v___x_1267_, v___x_1266_);
return v___x_1268_;
}
}
LEAN_EXPORT lean_object* _lean_main(lean_object* v_args_1272_){
_start:
{
uint32_t v___y_1275_; lean_object* v___y_1276_; lean_object* v___y_1277_; uint32_t v___y_1309_; lean_object* v___y_1310_; lean_object* v___y_1311_; uint32_t v___y_1323_; lean_object* v___y_1324_; lean_object* v___y_1325_; lean_object* v___y_1326_; lean_object* v___y_1327_; lean_object* v___x_1338_; lean_object* v___x_1339_; lean_object* v___x_1340_; 
v___x_1338_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00main_spec__13___closed__0));
v___x_1339_ = ((lean_object*)(l_main___closed__3));
v___x_1340_ = l_Lean_findSysroot(v___x_1339_);
if (lean_obj_tag(v___x_1340_) == 0)
{
lean_object* v_a_1341_; lean_object* v___x_1342_; lean_object* v___x_1343_; 
v_a_1341_ = lean_ctor_get(v___x_1340_, 0);
lean_inc(v_a_1341_);
lean_dec_ref_known(v___x_1340_, 1);
v___x_1342_ = lean_box(0);
v___x_1343_ = l_Lean_initSearchPath(v_a_1341_, v___x_1342_);
if (lean_obj_tag(v___x_1343_) == 0)
{
lean_object* v___x_1344_; lean_object* v___y_1346_; uint32_t v___y_1347_; lean_object* v___y_1348_; uint8_t v___y_1349_; size_t v___y_1350_; lean_object* v___y_1351_; uint8_t v___y_1352_; lean_object* v___y_1353_; lean_object* v___y_1354_; lean_object* v___y_1355_; lean_object* v_a_1356_; lean_object* v___y_1399_; lean_object* v___y_1400_; uint8_t v___y_1401_; size_t v___y_1402_; lean_object* v___y_1403_; lean_object* v___y_1404_; lean_object* v___y_1405_; lean_object* v___y_1406_; uint32_t v___y_1407_; uint8_t v___y_1408_; lean_object* v___y_1409_; lean_object* v___y_1410_; lean_object* v___y_1411_; lean_object* v___y_1412_; lean_object* v___y_1413_; lean_object* v___y_1442_; uint32_t v___y_1443_; lean_object* v___y_1444_; size_t v___y_1445_; uint8_t v___y_1446_; uint8_t v___y_1447_; lean_object* v___y_1448_; lean_object* v___y_1449_; lean_object* v___y_1450_; lean_object* v___y_1451_; lean_object* v___y_1452_; lean_object* v_a_1453_; lean_object* v___y_1461_; lean_object* v___y_1462_; size_t v___y_1463_; uint8_t v___y_1464_; lean_object* v___y_1465_; lean_object* v___y_1466_; lean_object* v___y_1467_; lean_object* v___y_1468_; uint32_t v___y_1469_; lean_object* v___y_1470_; uint8_t v___y_1471_; lean_object* v___y_1472_; lean_object* v___y_1473_; lean_object* v___y_1474_; lean_object* v___y_1475_; lean_object* v___y_1505_; lean_object* v___y_1506_; size_t v___y_1507_; uint8_t v___y_1508_; lean_object* v___y_1509_; lean_object* v___y_1510_; uint32_t v___y_1511_; lean_object* v___y_1512_; lean_object* v___y_1513_; uint8_t v___y_1514_; lean_object* v___y_1515_; lean_object* v___y_1516_; lean_object* v___y_1517_; lean_object* v___y_1518_; lean_object* v___y_1525_; lean_object* v___y_1526_; size_t v___y_1527_; uint8_t v___y_1528_; lean_object* v___y_1529_; lean_object* v___y_1530_; uint32_t v___y_1531_; lean_object* v___y_1532_; uint8_t v___y_1533_; lean_object* v___y_1534_; lean_object* v___y_1535_; lean_object* v___y_1536_; lean_object* v___y_1537_; lean_object* v___y_1553_; uint32_t v___y_1554_; lean_object* v___y_1555_; uint8_t v___y_1556_; size_t v___y_1557_; uint8_t v___y_1558_; lean_object* v___y_1559_; lean_object* v___y_1560_; lean_object* v___y_1561_; lean_object* v___y_1562_; lean_object* v___y_1563_; lean_object* v___y_1564_; lean_object* v_a_1565_; lean_object* v___y_1580_; lean_object* v___y_1581_; size_t v___y_1582_; uint8_t v___y_1583_; lean_object* v___y_1584_; lean_object* v___y_1585_; lean_object* v___y_1586_; lean_object* v___y_1587_; uint32_t v___y_1588_; lean_object* v___y_1589_; lean_object* v___y_1590_; uint8_t v___y_1591_; lean_object* v___y_1592_; lean_object* v___y_1593_; lean_object* v___y_1594_; lean_object* v___y_1595_; lean_object* v___y_1596_; lean_object* v___y_1625_; lean_object* v___y_1626_; size_t v___y_1627_; uint8_t v___y_1628_; lean_object* v___y_1629_; lean_object* v___y_1630_; lean_object* v___y_1631_; lean_object* v___y_1632_; uint32_t v___y_1633_; lean_object* v___y_1634_; uint8_t v___y_1635_; lean_object* v___y_1636_; lean_object* v___y_1637_; lean_object* v___y_1638_; lean_object* v___y_1639_; lean_object* v_a_1640_; lean_object* v___y_1650_; lean_object* v___y_1651_; uint8_t v___y_1652_; size_t v___y_1653_; lean_object* v___y_1654_; lean_object* v___y_1655_; lean_object* v___y_1656_; lean_object* v___y_1657_; uint32_t v___y_1658_; lean_object* v___y_1659_; uint8_t v___y_1660_; lean_object* v___y_1661_; lean_object* v___y_1662_; lean_object* v___y_1663_; lean_object* v___y_1664_; lean_object* v___y_1665_; size_t v___y_1692_; lean_object* v___y_1693_; lean_object* v___y_1694_; lean_object* v___y_1695_; lean_object* v___y_1696_; lean_object* v___y_1762_; lean_object* v___y_1763_; lean_object* v___x_1772_; lean_object* v___y_1774_; 
lean_dec_ref_known(v___x_1343_, 1);
v___x_1344_ = lean_unsigned_to_nat(0u);
v___x_1772_ = l_List_get_x21Internal___redArg(v___x_1338_, v_args_1272_, v___x_1344_);
if (lean_obj_tag(v_args_1272_) == 1)
{
lean_object* v_tail_1795_; 
v_tail_1795_ = lean_ctor_get(v_args_1272_, 1);
lean_inc(v_tail_1795_);
lean_dec_ref_known(v_args_1272_, 2);
if (lean_obj_tag(v_tail_1795_) == 1)
{
lean_object* v_head_1796_; lean_object* v_tail_1797_; lean_object* v___x_1798_; uint8_t v___x_1799_; 
v_head_1796_ = lean_ctor_get(v_tail_1795_, 0);
lean_inc(v_head_1796_);
v_tail_1797_ = lean_ctor_get(v_tail_1795_, 1);
lean_inc(v_tail_1797_);
lean_dec_ref_known(v_tail_1795_, 2);
v___x_1798_ = ((lean_object*)(l_main___closed__29));
v___x_1799_ = lean_string_dec_eq(v_head_1796_, v___x_1798_);
lean_dec(v_head_1796_);
if (v___x_1799_ == 0)
{
lean_dec(v_tail_1797_);
goto v___jp_1791_;
}
else
{
if (lean_obj_tag(v_tail_1797_) == 1)
{
lean_object* v_tail_1800_; 
v_tail_1800_ = lean_ctor_get(v_tail_1797_, 1);
if (lean_obj_tag(v_tail_1800_) == 0)
{
lean_object* v_head_1801_; lean_object* v___x_1802_; lean_object* v___x_1803_; 
v_head_1801_ = lean_ctor_get(v_tail_1797_, 0);
lean_inc(v_head_1801_);
lean_dec_ref_known(v_tail_1797_, 2);
v___x_1802_ = l_String_toName(v_head_1801_);
v___x_1803_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v___x_1803_, 0, v___x_1802_);
v___y_1774_ = v___x_1803_;
goto v___jp_1773_;
}
else
{
lean_dec_ref_known(v_tail_1797_, 2);
goto v___jp_1793_;
}
}
else
{
lean_dec(v_tail_1797_);
goto v___jp_1793_;
}
}
}
else
{
lean_dec(v_tail_1795_);
goto v___jp_1791_;
}
}
else
{
lean_dec(v_args_1272_);
goto v___jp_1791_;
}
v___jp_1345_:
{
lean_object* v___x_1357_; lean_object* v___x_1358_; lean_object* v___x_1359_; size_t v_sz_1360_; lean_object* v___x_1361_; 
v___x_1357_ = lean_box(0);
v___x_1358_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1358_, 0, v___y_1351_);
lean_ctor_set(v___x_1358_, 1, v___x_1344_);
v___x_1359_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1359_, 0, v___x_1357_);
lean_ctor_set(v___x_1359_, 1, v___x_1358_);
v_sz_1360_ = lean_array_size(v___y_1346_);
lean_inc_ref(v___y_1353_);
v___x_1361_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__7(v_a_1356_, v___y_1355_, v___y_1353_, v___y_1346_, v_sz_1360_, v___y_1350_, v___x_1359_);
lean_dec_ref(v___y_1346_);
lean_dec(v___y_1355_);
lean_dec_ref(v_a_1356_);
if (lean_obj_tag(v___x_1361_) == 0)
{
lean_object* v_a_1362_; lean_object* v___x_1364_; uint8_t v_isShared_1365_; uint8_t v_isSharedCheck_1389_; 
v_a_1362_ = lean_ctor_get(v___x_1361_, 0);
v_isSharedCheck_1389_ = !lean_is_exclusive(v___x_1361_);
if (v_isSharedCheck_1389_ == 0)
{
v___x_1364_ = v___x_1361_;
v_isShared_1365_ = v_isSharedCheck_1389_;
goto v_resetjp_1363_;
}
else
{
lean_inc(v_a_1362_);
lean_dec(v___x_1361_);
v___x_1364_ = lean_box(0);
v_isShared_1365_ = v_isSharedCheck_1389_;
goto v_resetjp_1363_;
}
v_resetjp_1363_:
{
lean_object* v_fst_1366_; 
v_fst_1366_ = lean_ctor_get(v_a_1362_, 0);
if (lean_obj_tag(v_fst_1366_) == 0)
{
lean_object* v_snd_1367_; lean_object* v_fst_1368_; lean_object* v_snd_1369_; lean_object* v___x_1370_; 
lean_del_object(v___x_1364_);
v_snd_1367_ = lean_ctor_get(v_a_1362_, 1);
lean_inc(v_snd_1367_);
lean_dec(v_a_1362_);
v_fst_1368_ = lean_ctor_get(v_snd_1367_, 0);
lean_inc(v_fst_1368_);
v_snd_1369_ = lean_ctor_get(v_snd_1367_, 1);
lean_inc(v_snd_1369_);
lean_dec(v_snd_1367_);
lean_inc(v___y_1354_);
v___x_1370_ = lean_environment_find(v_fst_1368_, v___y_1354_);
if (lean_obj_tag(v___x_1370_) == 1)
{
lean_object* v_val_1371_; lean_object* v___x_1372_; 
v_val_1371_ = lean_ctor_get(v___x_1370_, 0);
lean_inc(v_val_1371_);
lean_dec_ref_known(v___x_1370_, 1);
lean_inc(v___y_1354_);
v___x_1372_ = l_Lean_Environment_find_x3f(v___y_1353_, v___y_1354_, v___y_1352_);
if (lean_obj_tag(v___x_1372_) == 1)
{
lean_object* v_val_1373_; lean_object* v___x_1374_; lean_object* v___x_1375_; lean_object* v___x_1376_; lean_object* v___x_1377_; lean_object* v___x_1378_; lean_object* v___x_1379_; lean_object* v___x_1380_; lean_object* v___x_1381_; uint8_t v___x_1382_; 
v_val_1373_ = lean_ctor_get(v___x_1372_, 0);
lean_inc(v_val_1373_);
lean_dec_ref_known(v___x_1372_, 1);
v___x_1374_ = ((lean_object*)(l_main___closed__4));
v___x_1375_ = l_Lean_ConstantInfo_name(v_val_1371_);
v___x_1376_ = l_Lean_Name_toStringWithToken___at___00Lean_Name_toString_spec__0(v___x_1375_, v___y_1349_);
v___x_1377_ = lean_string_append(v___x_1374_, v___x_1376_);
lean_dec_ref(v___x_1376_);
v___x_1378_ = ((lean_object*)(l_main___closed__5));
v___x_1379_ = lean_string_append(v___x_1377_, v___x_1378_);
v___x_1380_ = l_Lean_ConstantInfo_type(v_val_1371_);
lean_dec(v_val_1371_);
v___x_1381_ = l_Lean_ConstantInfo_type(v_val_1373_);
lean_dec(v_val_1373_);
v___x_1382_ = lean_expr_eqv(v___x_1380_, v___x_1381_);
lean_dec_ref(v___x_1381_);
lean_dec_ref(v___x_1380_);
if (v___x_1382_ == 0)
{
lean_object* v___x_1383_; 
v___x_1383_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_forInStep___at___00Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__12_spec__15___closed__7));
v___y_1323_ = v___y_1347_;
v___y_1324_ = v___y_1348_;
v___y_1325_ = v___x_1379_;
v___y_1326_ = v_snd_1369_;
v___y_1327_ = v___x_1383_;
goto v___jp_1322_;
}
else
{
lean_object* v___x_1384_; 
v___x_1384_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_forInStep___at___00Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__12_spec__15___closed__8));
v___y_1323_ = v___y_1347_;
v___y_1324_ = v___y_1348_;
v___y_1325_ = v___x_1379_;
v___y_1326_ = v_snd_1369_;
v___y_1327_ = v___x_1384_;
goto v___jp_1322_;
}
}
else
{
lean_dec(v___x_1372_);
lean_dec(v_val_1371_);
v___y_1309_ = v___y_1347_;
v___y_1310_ = v___y_1348_;
v___y_1311_ = v_snd_1369_;
goto v___jp_1308_;
}
}
else
{
lean_dec(v___x_1370_);
lean_dec_ref(v___y_1353_);
v___y_1309_ = v___y_1347_;
v___y_1310_ = v___y_1348_;
v___y_1311_ = v_snd_1369_;
goto v___jp_1308_;
}
}
else
{
lean_object* v_val_1385_; lean_object* v___x_1387_; 
lean_inc_ref(v_fst_1366_);
lean_dec(v_a_1362_);
lean_dec_ref(v___y_1353_);
lean_dec(v___y_1348_);
v_val_1385_ = lean_ctor_get(v_fst_1366_, 0);
lean_inc(v_val_1385_);
lean_dec_ref_known(v_fst_1366_, 1);
if (v_isShared_1365_ == 0)
{
lean_ctor_set(v___x_1364_, 0, v_val_1385_);
v___x_1387_ = v___x_1364_;
goto v_reusejp_1386_;
}
else
{
lean_object* v_reuseFailAlloc_1388_; 
v_reuseFailAlloc_1388_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1388_, 0, v_val_1385_);
v___x_1387_ = v_reuseFailAlloc_1388_;
goto v_reusejp_1386_;
}
v_reusejp_1386_:
{
return v___x_1387_;
}
}
}
}
else
{
lean_object* v_a_1390_; lean_object* v___x_1392_; uint8_t v_isShared_1393_; uint8_t v_isSharedCheck_1397_; 
lean_dec_ref(v___y_1353_);
lean_dec(v___y_1348_);
v_a_1390_ = lean_ctor_get(v___x_1361_, 0);
v_isSharedCheck_1397_ = !lean_is_exclusive(v___x_1361_);
if (v_isSharedCheck_1397_ == 0)
{
v___x_1392_ = v___x_1361_;
v_isShared_1393_ = v_isSharedCheck_1397_;
goto v_resetjp_1391_;
}
else
{
lean_inc(v_a_1390_);
lean_dec(v___x_1361_);
v___x_1392_ = lean_box(0);
v_isShared_1393_ = v_isSharedCheck_1397_;
goto v_resetjp_1391_;
}
v_resetjp_1391_:
{
lean_object* v___x_1395_; 
if (v_isShared_1393_ == 0)
{
v___x_1395_ = v___x_1392_;
goto v_reusejp_1394_;
}
else
{
lean_object* v_reuseFailAlloc_1396_; 
v_reuseFailAlloc_1396_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1396_, 0, v_a_1390_);
v___x_1395_ = v_reuseFailAlloc_1396_;
goto v_reusejp_1394_;
}
v_reusejp_1394_:
{
return v___x_1395_;
}
}
}
}
v___jp_1398_:
{
lean_object* v___x_1414_; lean_object* v___x_1415_; 
lean_inc(v___y_1412_);
lean_inc_ref(v___y_1409_);
v___x_1414_ = l_Std_DHashMap_Internal_Raw_u2080_insert___at___00__private_Lean_Compiler_LCNF_EmitC_0__Lean_Compiler_LCNF_Arg_toCString_spec__1___redArg(v___y_1409_, v___y_1412_, v___y_1413_);
v___x_1415_ = l_Lean_Kernel_Environment_replay(v___x_1414_, v___y_1404_);
lean_dec_ref(v___x_1414_);
if (lean_obj_tag(v___x_1415_) == 0)
{
lean_object* v_a_1416_; lean_object* v___x_1417_; lean_object* v___x_1418_; 
v_a_1416_ = lean_ctor_get(v___x_1415_, 0);
lean_inc(v_a_1416_);
lean_dec_ref_known(v___x_1415_, 1);
v___x_1417_ = ((lean_object*)(l_main___closed__6));
v___x_1418_ = l_out(v___x_1417_);
if (lean_obj_tag(v___x_1418_) == 0)
{
lean_object* v___x_1419_; lean_object* v___x_1420_; lean_object* v___x_1421_; lean_object* v___x_1422_; lean_object* v_a_1423_; lean_object* v_a_1424_; 
lean_dec_ref_known(v___x_1418_, 1);
v___x_1419_ = lean_box(0);
v___x_1420_ = lean_mk_array(v___y_1405_, v___x_1419_);
v___x_1421_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1421_, 0, v___x_1344_);
lean_ctor_set(v___x_1421_, 1, v___x_1420_);
v___x_1422_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__8(v___y_1410_, v___y_1399_, v___x_1421_, v___y_1403_);
v_a_1423_ = lean_ctor_get(v___x_1422_, 0);
lean_inc(v_a_1423_);
lean_dec_ref(v___x_1422_);
v_a_1424_ = lean_ctor_get(v_a_1423_, 0);
lean_inc(v_a_1424_);
lean_dec(v_a_1423_);
v___y_1346_ = v___y_1399_;
v___y_1347_ = v___y_1407_;
v___y_1348_ = v___y_1400_;
v___y_1349_ = v___y_1401_;
v___y_1350_ = v___y_1402_;
v___y_1351_ = v_a_1416_;
v___y_1352_ = v___y_1408_;
v___y_1353_ = v___y_1410_;
v___y_1354_ = v___y_1411_;
v___y_1355_ = v___y_1406_;
v_a_1356_ = v_a_1424_;
goto v___jp_1345_;
}
else
{
lean_object* v_a_1425_; lean_object* v___x_1427_; uint8_t v_isShared_1428_; uint8_t v_isSharedCheck_1432_; 
lean_dec(v_a_1416_);
lean_dec_ref(v___y_1410_);
lean_dec(v___y_1406_);
lean_dec(v___y_1405_);
lean_dec(v___y_1403_);
lean_dec(v___y_1400_);
lean_dec_ref(v___y_1399_);
v_a_1425_ = lean_ctor_get(v___x_1418_, 0);
v_isSharedCheck_1432_ = !lean_is_exclusive(v___x_1418_);
if (v_isSharedCheck_1432_ == 0)
{
v___x_1427_ = v___x_1418_;
v_isShared_1428_ = v_isSharedCheck_1432_;
goto v_resetjp_1426_;
}
else
{
lean_inc(v_a_1425_);
lean_dec(v___x_1418_);
v___x_1427_ = lean_box(0);
v_isShared_1428_ = v_isSharedCheck_1432_;
goto v_resetjp_1426_;
}
v_resetjp_1426_:
{
lean_object* v___x_1430_; 
if (v_isShared_1428_ == 0)
{
v___x_1430_ = v___x_1427_;
goto v_reusejp_1429_;
}
else
{
lean_object* v_reuseFailAlloc_1431_; 
v_reuseFailAlloc_1431_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1431_, 0, v_a_1425_);
v___x_1430_ = v_reuseFailAlloc_1431_;
goto v_reusejp_1429_;
}
v_reusejp_1429_:
{
return v___x_1430_;
}
}
}
}
else
{
lean_object* v_a_1433_; lean_object* v___x_1435_; uint8_t v_isShared_1436_; uint8_t v_isSharedCheck_1440_; 
lean_dec_ref(v___y_1410_);
lean_dec(v___y_1406_);
lean_dec(v___y_1405_);
lean_dec(v___y_1403_);
lean_dec(v___y_1400_);
lean_dec_ref(v___y_1399_);
v_a_1433_ = lean_ctor_get(v___x_1415_, 0);
v_isSharedCheck_1440_ = !lean_is_exclusive(v___x_1415_);
if (v_isSharedCheck_1440_ == 0)
{
v___x_1435_ = v___x_1415_;
v_isShared_1436_ = v_isSharedCheck_1440_;
goto v_resetjp_1434_;
}
else
{
lean_inc(v_a_1433_);
lean_dec(v___x_1415_);
v___x_1435_ = lean_box(0);
v_isShared_1436_ = v_isSharedCheck_1440_;
goto v_resetjp_1434_;
}
v_resetjp_1434_:
{
lean_object* v___x_1438_; 
if (v_isShared_1436_ == 0)
{
v___x_1438_ = v___x_1435_;
goto v_reusejp_1437_;
}
else
{
lean_object* v_reuseFailAlloc_1439_; 
v_reuseFailAlloc_1439_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1439_, 0, v_a_1433_);
v___x_1438_ = v_reuseFailAlloc_1439_;
goto v_reusejp_1437_;
}
v_reusejp_1437_:
{
return v___x_1438_;
}
}
}
}
v___jp_1441_:
{
lean_object* v___x_1454_; lean_object* v___x_1455_; lean_object* v___x_1456_; 
v___x_1454_ = lean_unsigned_to_nat(16u);
v___x_1455_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__7_spec__7___closed__1, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__7_spec__7___closed__1_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__7_spec__7___closed__1);
lean_inc(v___y_1451_);
lean_inc_ref(v___y_1449_);
v___x_1456_ = l_Lean_Environment_find_x3f(v___y_1449_, v___y_1451_, v___y_1447_);
if (lean_obj_tag(v___x_1456_) == 0)
{
lean_object* v___x_1457_; lean_object* v___x_1458_; 
v___x_1457_ = lean_obj_once(&l_Std_DTreeMap_Internal_Impl_forInStep___at___00Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__12_spec__15___closed__17, &l_Std_DTreeMap_Internal_Impl_forInStep___at___00Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__12_spec__15___closed__17_once, _init_l_Std_DTreeMap_Internal_Impl_forInStep___at___00Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__12_spec__15___closed__17);
v___x_1458_ = l_panic___at___00__private_Lean_Compiler_LCNF_EmitC_0__Lean_Compiler_LCNF_emitMainFnIfNeeded_emitMainFn_spec__0(v___x_1457_);
v___y_1399_ = v___y_1442_;
v___y_1400_ = v___y_1444_;
v___y_1401_ = v___y_1446_;
v___y_1402_ = v___y_1445_;
v___y_1403_ = v___y_1448_;
v___y_1404_ = v_a_1453_;
v___y_1405_ = v___x_1454_;
v___y_1406_ = v___y_1452_;
v___y_1407_ = v___y_1443_;
v___y_1408_ = v___y_1447_;
v___y_1409_ = v___x_1455_;
v___y_1410_ = v___y_1449_;
v___y_1411_ = v___y_1450_;
v___y_1412_ = v___y_1451_;
v___y_1413_ = v___x_1458_;
goto v___jp_1398_;
}
else
{
lean_object* v_val_1459_; 
v_val_1459_ = lean_ctor_get(v___x_1456_, 0);
lean_inc(v_val_1459_);
lean_dec_ref_known(v___x_1456_, 1);
v___y_1399_ = v___y_1442_;
v___y_1400_ = v___y_1444_;
v___y_1401_ = v___y_1446_;
v___y_1402_ = v___y_1445_;
v___y_1403_ = v___y_1448_;
v___y_1404_ = v_a_1453_;
v___y_1405_ = v___x_1454_;
v___y_1406_ = v___y_1452_;
v___y_1407_ = v___y_1443_;
v___y_1408_ = v___y_1447_;
v___y_1409_ = v___x_1455_;
v___y_1410_ = v___y_1449_;
v___y_1411_ = v___y_1450_;
v___y_1412_ = v___y_1451_;
v___y_1413_ = v_val_1459_;
goto v___jp_1398_;
}
}
v___jp_1460_:
{
lean_object* v___x_1476_; lean_object* v___x_1477_; lean_object* v___x_1478_; lean_object* v___x_1479_; lean_object* v___x_1480_; 
v___x_1476_ = lean_nat_sub(v___y_1475_, v___y_1465_);
lean_dec(v___y_1465_);
lean_dec(v___y_1475_);
v___x_1477_ = l_Nat_reprFast(v___x_1476_);
v___x_1478_ = lean_string_append(v___y_1468_, v___x_1477_);
lean_dec_ref(v___x_1477_);
v___x_1479_ = lean_string_append(v___x_1478_, v___y_1470_);
v___x_1480_ = l_out(v___x_1479_);
if (lean_obj_tag(v___x_1480_) == 0)
{
lean_object* v___x_1481_; lean_object* v___x_1482_; 
lean_dec_ref_known(v___x_1480_, 1);
v___x_1481_ = ((lean_object*)(l_Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__9___closed__1));
v___x_1482_ = l_Lean_mkEmptyEnvironment(v___y_1469_);
if (lean_obj_tag(v___x_1482_) == 0)
{
lean_object* v_a_1483_; lean_object* v___x_1484_; lean_object* v___x_1485_; lean_object* v_a_1486_; lean_object* v_a_1487_; 
v_a_1483_ = lean_ctor_get(v___x_1482_, 0);
lean_inc(v_a_1483_);
lean_dec_ref_known(v___x_1482_, 1);
v___x_1484_ = lean_elab_environment_to_kernel_env(v_a_1483_);
lean_inc_ref(v___y_1472_);
v___x_1485_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__9(v___y_1466_, v___y_1472_, v___x_1484_, v___y_1474_);
v_a_1486_ = lean_ctor_get(v___x_1485_, 0);
lean_inc(v_a_1486_);
lean_dec_ref(v___x_1485_);
v_a_1487_ = lean_ctor_get(v_a_1486_, 0);
lean_inc(v_a_1487_);
lean_dec(v_a_1486_);
v___y_1442_ = v___y_1461_;
v___y_1443_ = v___y_1469_;
v___y_1444_ = v___y_1462_;
v___y_1445_ = v___y_1463_;
v___y_1446_ = v___y_1464_;
v___y_1447_ = v___y_1471_;
v___y_1448_ = v___y_1466_;
v___y_1449_ = v___y_1472_;
v___y_1450_ = v___y_1473_;
v___y_1451_ = v___x_1481_;
v___y_1452_ = v___y_1467_;
v_a_1453_ = v_a_1487_;
goto v___jp_1441_;
}
else
{
lean_object* v_a_1488_; lean_object* v___x_1490_; uint8_t v_isShared_1491_; uint8_t v_isSharedCheck_1495_; 
lean_dec(v___y_1474_);
lean_dec_ref(v___y_1472_);
lean_dec(v___y_1467_);
lean_dec(v___y_1466_);
lean_dec(v___y_1462_);
lean_dec_ref(v___y_1461_);
v_a_1488_ = lean_ctor_get(v___x_1482_, 0);
v_isSharedCheck_1495_ = !lean_is_exclusive(v___x_1482_);
if (v_isSharedCheck_1495_ == 0)
{
v___x_1490_ = v___x_1482_;
v_isShared_1491_ = v_isSharedCheck_1495_;
goto v_resetjp_1489_;
}
else
{
lean_inc(v_a_1488_);
lean_dec(v___x_1482_);
v___x_1490_ = lean_box(0);
v_isShared_1491_ = v_isSharedCheck_1495_;
goto v_resetjp_1489_;
}
v_resetjp_1489_:
{
lean_object* v___x_1493_; 
if (v_isShared_1491_ == 0)
{
v___x_1493_ = v___x_1490_;
goto v_reusejp_1492_;
}
else
{
lean_object* v_reuseFailAlloc_1494_; 
v_reuseFailAlloc_1494_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1494_, 0, v_a_1488_);
v___x_1493_ = v_reuseFailAlloc_1494_;
goto v_reusejp_1492_;
}
v_reusejp_1492_:
{
return v___x_1493_;
}
}
}
}
else
{
lean_object* v_a_1496_; lean_object* v___x_1498_; uint8_t v_isShared_1499_; uint8_t v_isSharedCheck_1503_; 
lean_dec(v___y_1474_);
lean_dec_ref(v___y_1472_);
lean_dec(v___y_1467_);
lean_dec(v___y_1466_);
lean_dec(v___y_1462_);
lean_dec_ref(v___y_1461_);
v_a_1496_ = lean_ctor_get(v___x_1480_, 0);
v_isSharedCheck_1503_ = !lean_is_exclusive(v___x_1480_);
if (v_isSharedCheck_1503_ == 0)
{
v___x_1498_ = v___x_1480_;
v_isShared_1499_ = v_isSharedCheck_1503_;
goto v_resetjp_1497_;
}
else
{
lean_inc(v_a_1496_);
lean_dec(v___x_1480_);
v___x_1498_ = lean_box(0);
v_isShared_1499_ = v_isSharedCheck_1503_;
goto v_resetjp_1497_;
}
v_resetjp_1497_:
{
lean_object* v___x_1501_; 
if (v_isShared_1499_ == 0)
{
v___x_1501_ = v___x_1498_;
goto v_reusejp_1500_;
}
else
{
lean_object* v_reuseFailAlloc_1502_; 
v_reuseFailAlloc_1502_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1502_, 0, v_a_1496_);
v___x_1501_ = v_reuseFailAlloc_1502_;
goto v_reusejp_1500_;
}
v_reusejp_1500_:
{
return v___x_1501_;
}
}
}
}
v___jp_1504_:
{
lean_object* v___x_1519_; lean_object* v___x_1520_; lean_object* v___x_1521_; lean_object* v___x_1522_; 
lean_inc(v___y_1518_);
v___x_1519_ = l_Nat_reprFast(v___y_1518_);
lean_inc_ref(v___y_1512_);
v___x_1520_ = lean_string_append(v___y_1512_, v___x_1519_);
lean_dec_ref(v___x_1519_);
v___x_1521_ = ((lean_object*)(l_main___closed__7));
v___x_1522_ = lean_string_append(v___x_1520_, v___x_1521_);
if (lean_obj_tag(v___y_1517_) == 0)
{
lean_object* v_size_1523_; 
v_size_1523_ = lean_ctor_get(v___y_1517_, 0);
lean_inc(v_size_1523_);
v___y_1461_ = v___y_1505_;
v___y_1462_ = v___y_1506_;
v___y_1463_ = v___y_1507_;
v___y_1464_ = v___y_1508_;
v___y_1465_ = v___y_1518_;
v___y_1466_ = v___y_1509_;
v___y_1467_ = v___y_1510_;
v___y_1468_ = v___x_1522_;
v___y_1469_ = v___y_1511_;
v___y_1470_ = v___y_1513_;
v___y_1471_ = v___y_1514_;
v___y_1472_ = v___y_1515_;
v___y_1473_ = v___y_1516_;
v___y_1474_ = v___y_1517_;
v___y_1475_ = v_size_1523_;
goto v___jp_1460_;
}
else
{
v___y_1461_ = v___y_1505_;
v___y_1462_ = v___y_1506_;
v___y_1463_ = v___y_1507_;
v___y_1464_ = v___y_1508_;
v___y_1465_ = v___y_1518_;
v___y_1466_ = v___y_1509_;
v___y_1467_ = v___y_1510_;
v___y_1468_ = v___x_1522_;
v___y_1469_ = v___y_1511_;
v___y_1470_ = v___y_1513_;
v___y_1471_ = v___y_1514_;
v___y_1472_ = v___y_1515_;
v___y_1473_ = v___y_1516_;
v___y_1474_ = v___y_1517_;
v___y_1475_ = v___x_1344_;
goto v___jp_1460_;
}
}
v___jp_1524_:
{
lean_object* v___x_1538_; lean_object* v___x_1539_; lean_object* v___x_1540_; 
v___x_1538_ = lean_mk_empty_array_with_capacity(v___y_1537_);
lean_dec(v___y_1537_);
lean_inc(v___y_1529_);
v___x_1539_ = l_Std_DTreeMap_Internal_Impl_foldlM___at___00Std_DTreeMap_Internal_Impl_foldl___at___00Lean_Elab_Tactic_Doc_elabPrintTacTags_spec__8_spec__15(v___x_1538_, v___y_1529_);
lean_inc_ref(v___y_1534_);
v___x_1540_ = l_closureLoop(v___y_1534_, v___x_1539_, v___y_1536_);
if (lean_obj_tag(v___x_1540_) == 0)
{
lean_object* v_a_1541_; lean_object* v___x_1542_; 
v_a_1541_ = lean_ctor_get(v___x_1540_, 0);
lean_inc(v_a_1541_);
lean_dec_ref_known(v___x_1540_, 1);
v___x_1542_ = ((lean_object*)(l_main___closed__8));
if (lean_obj_tag(v___y_1529_) == 0)
{
lean_object* v_size_1543_; 
v_size_1543_ = lean_ctor_get(v___y_1529_, 0);
lean_inc(v_size_1543_);
v___y_1505_ = v___y_1525_;
v___y_1506_ = v___y_1526_;
v___y_1507_ = v___y_1527_;
v___y_1508_ = v___y_1528_;
v___y_1509_ = v___y_1529_;
v___y_1510_ = v___y_1530_;
v___y_1511_ = v___y_1531_;
v___y_1512_ = v___x_1542_;
v___y_1513_ = v___y_1532_;
v___y_1514_ = v___y_1533_;
v___y_1515_ = v___y_1534_;
v___y_1516_ = v___y_1535_;
v___y_1517_ = v_a_1541_;
v___y_1518_ = v_size_1543_;
goto v___jp_1504_;
}
else
{
v___y_1505_ = v___y_1525_;
v___y_1506_ = v___y_1526_;
v___y_1507_ = v___y_1527_;
v___y_1508_ = v___y_1528_;
v___y_1509_ = v___y_1529_;
v___y_1510_ = v___y_1530_;
v___y_1511_ = v___y_1531_;
v___y_1512_ = v___x_1542_;
v___y_1513_ = v___y_1532_;
v___y_1514_ = v___y_1533_;
v___y_1515_ = v___y_1534_;
v___y_1516_ = v___y_1535_;
v___y_1517_ = v_a_1541_;
v___y_1518_ = v___x_1344_;
goto v___jp_1504_;
}
}
else
{
lean_object* v_a_1544_; lean_object* v___x_1546_; uint8_t v_isShared_1547_; uint8_t v_isSharedCheck_1551_; 
lean_dec_ref(v___y_1534_);
lean_dec(v___y_1530_);
lean_dec(v___y_1529_);
lean_dec(v___y_1526_);
lean_dec_ref(v___y_1525_);
v_a_1544_ = lean_ctor_get(v___x_1540_, 0);
v_isSharedCheck_1551_ = !lean_is_exclusive(v___x_1540_);
if (v_isSharedCheck_1551_ == 0)
{
v___x_1546_ = v___x_1540_;
v_isShared_1547_ = v_isSharedCheck_1551_;
goto v_resetjp_1545_;
}
else
{
lean_inc(v_a_1544_);
lean_dec(v___x_1540_);
v___x_1546_ = lean_box(0);
v_isShared_1547_ = v_isSharedCheck_1551_;
goto v_resetjp_1545_;
}
v_resetjp_1545_:
{
lean_object* v___x_1549_; 
if (v_isShared_1547_ == 0)
{
v___x_1549_ = v___x_1546_;
goto v_reusejp_1548_;
}
else
{
lean_object* v_reuseFailAlloc_1550_; 
v_reuseFailAlloc_1550_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1550_, 0, v_a_1544_);
v___x_1549_ = v_reuseFailAlloc_1550_;
goto v_reusejp_1548_;
}
v_reusejp_1548_:
{
return v___x_1549_;
}
}
}
}
v___jp_1552_:
{
lean_object* v___x_1566_; lean_object* v___x_1567_; lean_object* v___x_1568_; 
v___x_1566_ = lean_unsigned_to_nat(3u);
v___x_1567_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1567_, 0, v___x_1344_);
lean_ctor_set(v___x_1567_, 1, v___x_1566_);
lean_ctor_set(v___x_1567_, 2, v___y_1560_);
lean_inc_ref(v___y_1561_);
v___x_1568_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00main_spec__5___redArg(v___y_1561_, v___x_1567_, v_a_1565_, v___x_1344_);
lean_dec_ref_known(v___x_1567_, 3);
if (lean_obj_tag(v___x_1568_) == 0)
{
lean_object* v_a_1569_; 
v_a_1569_ = lean_ctor_get(v___x_1568_, 0);
lean_inc(v_a_1569_);
lean_dec_ref_known(v___x_1568_, 1);
if (lean_obj_tag(v_a_1569_) == 0)
{
lean_object* v_size_1570_; 
v_size_1570_ = lean_ctor_get(v_a_1569_, 0);
lean_inc(v_size_1570_);
v___y_1525_ = v___y_1553_;
v___y_1526_ = v___y_1555_;
v___y_1527_ = v___y_1557_;
v___y_1528_ = v___y_1556_;
v___y_1529_ = v_a_1569_;
v___y_1530_ = v___y_1564_;
v___y_1531_ = v___y_1554_;
v___y_1532_ = v___y_1559_;
v___y_1533_ = v___y_1558_;
v___y_1534_ = v___y_1561_;
v___y_1535_ = v___y_1562_;
v___y_1536_ = v___y_1563_;
v___y_1537_ = v_size_1570_;
goto v___jp_1524_;
}
else
{
v___y_1525_ = v___y_1553_;
v___y_1526_ = v___y_1555_;
v___y_1527_ = v___y_1557_;
v___y_1528_ = v___y_1556_;
v___y_1529_ = v_a_1569_;
v___y_1530_ = v___y_1564_;
v___y_1531_ = v___y_1554_;
v___y_1532_ = v___y_1559_;
v___y_1533_ = v___y_1558_;
v___y_1534_ = v___y_1561_;
v___y_1535_ = v___y_1562_;
v___y_1536_ = v___y_1563_;
v___y_1537_ = v___x_1344_;
goto v___jp_1524_;
}
}
else
{
lean_object* v_a_1571_; lean_object* v___x_1573_; uint8_t v_isShared_1574_; uint8_t v_isSharedCheck_1578_; 
lean_dec(v___y_1564_);
lean_dec(v___y_1563_);
lean_dec_ref(v___y_1561_);
lean_dec(v___y_1555_);
lean_dec_ref(v___y_1553_);
v_a_1571_ = lean_ctor_get(v___x_1568_, 0);
v_isSharedCheck_1578_ = !lean_is_exclusive(v___x_1568_);
if (v_isSharedCheck_1578_ == 0)
{
v___x_1573_ = v___x_1568_;
v_isShared_1574_ = v_isSharedCheck_1578_;
goto v_resetjp_1572_;
}
else
{
lean_inc(v_a_1571_);
lean_dec(v___x_1568_);
v___x_1573_ = lean_box(0);
v_isShared_1574_ = v_isSharedCheck_1578_;
goto v_resetjp_1572_;
}
v_resetjp_1572_:
{
lean_object* v___x_1576_; 
if (v_isShared_1574_ == 0)
{
v___x_1576_ = v___x_1573_;
goto v_reusejp_1575_;
}
else
{
lean_object* v_reuseFailAlloc_1577_; 
v_reuseFailAlloc_1577_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1577_, 0, v_a_1571_);
v___x_1576_ = v_reuseFailAlloc_1577_;
goto v_reusejp_1575_;
}
v_reusejp_1575_:
{
return v___x_1576_;
}
}
}
}
v___jp_1579_:
{
lean_object* v___x_1597_; lean_object* v___x_1598_; lean_object* v___x_1599_; lean_object* v___x_1600_; lean_object* v___x_1601_; 
v___x_1597_ = l_Nat_reprFast(v___y_1596_);
v___x_1598_ = lean_string_append(v___y_1589_, v___x_1597_);
lean_dec_ref(v___x_1597_);
v___x_1599_ = ((lean_object*)(l_main___closed__9));
v___x_1600_ = lean_string_append(v___x_1598_, v___x_1599_);
v___x_1601_ = l_out(v___x_1600_);
if (lean_obj_tag(v___x_1601_) == 0)
{
lean_object* v___x_1602_; size_t v_sz_1603_; lean_object* v___x_1604_; 
lean_dec_ref_known(v___x_1601_, 1);
v___x_1602_ = lean_box(0);
v_sz_1603_ = lean_array_size(v___y_1586_);
v___x_1604_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__10(v___y_1580_, v___y_1586_, v_sz_1603_, v___y_1582_, v___x_1602_);
lean_dec_ref(v___y_1586_);
if (lean_obj_tag(v___x_1604_) == 0)
{
lean_object* v___x_1605_; lean_object* v_a_1606_; lean_object* v_a_1607_; 
lean_dec_ref_known(v___x_1604_, 1);
lean_inc(v___y_1595_);
v___x_1605_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__11(v___y_1593_, v___y_1580_, v___y_1587_, v___y_1584_, v___y_1595_);
lean_dec(v___y_1587_);
v_a_1606_ = lean_ctor_get(v___x_1605_, 0);
lean_inc(v_a_1606_);
lean_dec_ref(v___x_1605_);
v_a_1607_ = lean_ctor_get(v_a_1606_, 0);
lean_inc(v_a_1607_);
lean_dec(v_a_1606_);
v___y_1553_ = v___y_1580_;
v___y_1554_ = v___y_1588_;
v___y_1555_ = v___y_1581_;
v___y_1556_ = v___y_1583_;
v___y_1557_ = v___y_1582_;
v___y_1558_ = v___y_1591_;
v___y_1559_ = v___y_1590_;
v___y_1560_ = v___y_1592_;
v___y_1561_ = v___y_1593_;
v___y_1562_ = v___y_1594_;
v___y_1563_ = v___y_1595_;
v___y_1564_ = v___y_1585_;
v_a_1565_ = v_a_1607_;
goto v___jp_1552_;
}
else
{
lean_object* v_a_1608_; lean_object* v___x_1610_; uint8_t v_isShared_1611_; uint8_t v_isSharedCheck_1615_; 
lean_dec(v___y_1595_);
lean_dec_ref(v___y_1593_);
lean_dec(v___y_1592_);
lean_dec(v___y_1587_);
lean_dec(v___y_1585_);
lean_dec(v___y_1584_);
lean_dec(v___y_1581_);
lean_dec_ref(v___y_1580_);
v_a_1608_ = lean_ctor_get(v___x_1604_, 0);
v_isSharedCheck_1615_ = !lean_is_exclusive(v___x_1604_);
if (v_isSharedCheck_1615_ == 0)
{
v___x_1610_ = v___x_1604_;
v_isShared_1611_ = v_isSharedCheck_1615_;
goto v_resetjp_1609_;
}
else
{
lean_inc(v_a_1608_);
lean_dec(v___x_1604_);
v___x_1610_ = lean_box(0);
v_isShared_1611_ = v_isSharedCheck_1615_;
goto v_resetjp_1609_;
}
v_resetjp_1609_:
{
lean_object* v___x_1613_; 
if (v_isShared_1611_ == 0)
{
v___x_1613_ = v___x_1610_;
goto v_reusejp_1612_;
}
else
{
lean_object* v_reuseFailAlloc_1614_; 
v_reuseFailAlloc_1614_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1614_, 0, v_a_1608_);
v___x_1613_ = v_reuseFailAlloc_1614_;
goto v_reusejp_1612_;
}
v_reusejp_1612_:
{
return v___x_1613_;
}
}
}
}
else
{
lean_object* v_a_1616_; lean_object* v___x_1618_; uint8_t v_isShared_1619_; uint8_t v_isSharedCheck_1623_; 
lean_dec(v___y_1595_);
lean_dec_ref(v___y_1593_);
lean_dec(v___y_1592_);
lean_dec(v___y_1587_);
lean_dec_ref(v___y_1586_);
lean_dec(v___y_1585_);
lean_dec(v___y_1584_);
lean_dec(v___y_1581_);
lean_dec_ref(v___y_1580_);
v_a_1616_ = lean_ctor_get(v___x_1601_, 0);
v_isSharedCheck_1623_ = !lean_is_exclusive(v___x_1601_);
if (v_isSharedCheck_1623_ == 0)
{
v___x_1618_ = v___x_1601_;
v_isShared_1619_ = v_isSharedCheck_1623_;
goto v_resetjp_1617_;
}
else
{
lean_inc(v_a_1616_);
lean_dec(v___x_1601_);
v___x_1618_ = lean_box(0);
v_isShared_1619_ = v_isSharedCheck_1623_;
goto v_resetjp_1617_;
}
v_resetjp_1617_:
{
lean_object* v___x_1621_; 
if (v_isShared_1619_ == 0)
{
v___x_1621_ = v___x_1618_;
goto v_reusejp_1620_;
}
else
{
lean_object* v_reuseFailAlloc_1622_; 
v_reuseFailAlloc_1622_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1622_, 0, v_a_1616_);
v___x_1621_ = v_reuseFailAlloc_1622_;
goto v_reusejp_1620_;
}
v_reusejp_1620_:
{
return v___x_1621_;
}
}
}
}
v___jp_1624_:
{
lean_object* v_fst_1641_; lean_object* v_snd_1642_; lean_object* v___x_1643_; lean_object* v___x_1644_; lean_object* v___x_1645_; lean_object* v___x_1646_; lean_object* v___x_1647_; 
v_fst_1641_ = lean_ctor_get(v_a_1640_, 0);
lean_inc(v_fst_1641_);
v_snd_1642_ = lean_ctor_get(v_a_1640_, 1);
lean_inc(v_snd_1642_);
lean_dec_ref(v_a_1640_);
v___x_1643_ = ((lean_object*)(l_main___closed__10));
v___x_1644_ = l_Nat_reprFast(v_fst_1641_);
v___x_1645_ = lean_string_append(v___x_1643_, v___x_1644_);
lean_dec_ref(v___x_1644_);
v___x_1646_ = ((lean_object*)(l_main___closed__11));
v___x_1647_ = lean_string_append(v___x_1645_, v___x_1646_);
if (lean_obj_tag(v_snd_1642_) == 0)
{
lean_object* v_size_1648_; 
v_size_1648_ = lean_ctor_get(v_snd_1642_, 0);
lean_inc(v_size_1648_);
lean_dec_ref_known(v_snd_1642_, 5);
v___y_1580_ = v___y_1625_;
v___y_1581_ = v___y_1626_;
v___y_1582_ = v___y_1627_;
v___y_1583_ = v___y_1628_;
v___y_1584_ = v___y_1629_;
v___y_1585_ = v___y_1630_;
v___y_1586_ = v___y_1631_;
v___y_1587_ = v___y_1632_;
v___y_1588_ = v___y_1633_;
v___y_1589_ = v___x_1647_;
v___y_1590_ = v___y_1634_;
v___y_1591_ = v___y_1635_;
v___y_1592_ = v___y_1636_;
v___y_1593_ = v___y_1637_;
v___y_1594_ = v___y_1638_;
v___y_1595_ = v___y_1639_;
v___y_1596_ = v_size_1648_;
goto v___jp_1579_;
}
else
{
v___y_1580_ = v___y_1625_;
v___y_1581_ = v___y_1626_;
v___y_1582_ = v___y_1627_;
v___y_1583_ = v___y_1628_;
v___y_1584_ = v___y_1629_;
v___y_1585_ = v___y_1630_;
v___y_1586_ = v___y_1631_;
v___y_1587_ = v___y_1632_;
v___y_1588_ = v___y_1633_;
v___y_1589_ = v___x_1647_;
v___y_1590_ = v___y_1634_;
v___y_1591_ = v___y_1635_;
v___y_1592_ = v___y_1636_;
v___y_1593_ = v___y_1637_;
v___y_1594_ = v___y_1638_;
v___y_1595_ = v___y_1639_;
v___y_1596_ = v___x_1344_;
goto v___jp_1579_;
}
}
v___jp_1649_:
{
lean_object* v___x_1666_; lean_object* v___x_1667_; lean_object* v___x_1668_; lean_object* v___x_1669_; lean_object* v___x_1670_; 
v___x_1666_ = l_Nat_reprFast(v___y_1665_);
lean_inc_ref(v___y_1659_);
v___x_1667_ = lean_string_append(v___y_1659_, v___x_1666_);
lean_dec_ref(v___x_1666_);
v___x_1668_ = ((lean_object*)(l_main___closed__12));
v___x_1669_ = lean_string_append(v___x_1667_, v___x_1668_);
v___x_1670_ = l_out(v___x_1669_);
if (lean_obj_tag(v___x_1670_) == 0)
{
lean_object* v___x_1671_; lean_object* v___x_1672_; 
lean_dec_ref_known(v___x_1670_, 1);
lean_inc(v___y_1654_);
v___x_1671_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1671_, 0, v___x_1344_);
lean_ctor_set(v___x_1671_, 1, v___y_1654_);
lean_inc(v___y_1664_);
lean_inc_ref(v___y_1662_);
v___x_1672_ = l_Std_DTreeMap_Internal_Impl_forInStep___at___00main_spec__12(v___y_1662_, v___y_1650_, v___x_1671_, v___y_1664_);
if (lean_obj_tag(v___x_1672_) == 0)
{
lean_object* v_a_1673_; lean_object* v_a_1674_; 
v_a_1673_ = lean_ctor_get(v___x_1672_, 0);
lean_inc(v_a_1673_);
lean_dec_ref_known(v___x_1672_, 1);
v_a_1674_ = lean_ctor_get(v_a_1673_, 0);
lean_inc(v_a_1674_);
lean_dec(v_a_1673_);
v___y_1625_ = v___y_1650_;
v___y_1626_ = v___y_1651_;
v___y_1627_ = v___y_1653_;
v___y_1628_ = v___y_1652_;
v___y_1629_ = v___y_1654_;
v___y_1630_ = v___y_1656_;
v___y_1631_ = v___y_1655_;
v___y_1632_ = v___y_1657_;
v___y_1633_ = v___y_1658_;
v___y_1634_ = v___x_1668_;
v___y_1635_ = v___y_1660_;
v___y_1636_ = v___y_1661_;
v___y_1637_ = v___y_1662_;
v___y_1638_ = v___y_1663_;
v___y_1639_ = v___y_1664_;
v_a_1640_ = v_a_1674_;
goto v___jp_1624_;
}
else
{
lean_object* v_a_1675_; lean_object* v___x_1677_; uint8_t v_isShared_1678_; uint8_t v_isSharedCheck_1682_; 
lean_dec(v___y_1664_);
lean_dec_ref(v___y_1662_);
lean_dec(v___y_1661_);
lean_dec(v___y_1657_);
lean_dec(v___y_1656_);
lean_dec_ref(v___y_1655_);
lean_dec(v___y_1654_);
lean_dec(v___y_1651_);
lean_dec_ref(v___y_1650_);
v_a_1675_ = lean_ctor_get(v___x_1672_, 0);
v_isSharedCheck_1682_ = !lean_is_exclusive(v___x_1672_);
if (v_isSharedCheck_1682_ == 0)
{
v___x_1677_ = v___x_1672_;
v_isShared_1678_ = v_isSharedCheck_1682_;
goto v_resetjp_1676_;
}
else
{
lean_inc(v_a_1675_);
lean_dec(v___x_1672_);
v___x_1677_ = lean_box(0);
v_isShared_1678_ = v_isSharedCheck_1682_;
goto v_resetjp_1676_;
}
v_resetjp_1676_:
{
lean_object* v___x_1680_; 
if (v_isShared_1678_ == 0)
{
v___x_1680_ = v___x_1677_;
goto v_reusejp_1679_;
}
else
{
lean_object* v_reuseFailAlloc_1681_; 
v_reuseFailAlloc_1681_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1681_, 0, v_a_1675_);
v___x_1680_ = v_reuseFailAlloc_1681_;
goto v_reusejp_1679_;
}
v_reusejp_1679_:
{
return v___x_1680_;
}
}
}
}
else
{
lean_object* v_a_1683_; lean_object* v___x_1685_; uint8_t v_isShared_1686_; uint8_t v_isSharedCheck_1690_; 
lean_dec(v___y_1664_);
lean_dec_ref(v___y_1662_);
lean_dec(v___y_1661_);
lean_dec(v___y_1657_);
lean_dec(v___y_1656_);
lean_dec_ref(v___y_1655_);
lean_dec(v___y_1654_);
lean_dec(v___y_1651_);
lean_dec_ref(v___y_1650_);
v_a_1683_ = lean_ctor_get(v___x_1670_, 0);
v_isSharedCheck_1690_ = !lean_is_exclusive(v___x_1670_);
if (v_isSharedCheck_1690_ == 0)
{
v___x_1685_ = v___x_1670_;
v_isShared_1686_ = v_isSharedCheck_1690_;
goto v_resetjp_1684_;
}
else
{
lean_inc(v_a_1683_);
lean_dec(v___x_1670_);
v___x_1685_ = lean_box(0);
v_isShared_1686_ = v_isSharedCheck_1690_;
goto v_resetjp_1684_;
}
v_resetjp_1684_:
{
lean_object* v___x_1688_; 
if (v_isShared_1686_ == 0)
{
v___x_1688_ = v___x_1685_;
goto v_reusejp_1687_;
}
else
{
lean_object* v_reuseFailAlloc_1689_; 
v_reuseFailAlloc_1689_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1689_, 0, v_a_1683_);
v___x_1688_ = v_reuseFailAlloc_1689_;
goto v_reusejp_1687_;
}
v_reusejp_1687_:
{
return v___x_1688_;
}
}
}
}
v___jp_1691_:
{
lean_object* v___x_1697_; lean_object* v_a_1698_; uint8_t v___x_1699_; uint8_t v___x_1700_; lean_object* v___x_1701_; lean_object* v___x_1702_; lean_object* v___x_1703_; uint32_t v___x_1704_; lean_object* v___x_1705_; uint8_t v___x_1706_; lean_object* v___x_1707_; lean_object* v___x_1708_; 
v___x_1697_ = l_main___lam__0();
v_a_1698_ = lean_ctor_get(v___x_1697_, 0);
lean_inc(v_a_1698_);
lean_dec_ref(v___x_1697_);
v___x_1699_ = 0;
v___x_1700_ = 1;
v___x_1701_ = lean_unsigned_to_nat(1u);
v___x_1702_ = ((lean_object*)(l_main___closed__16));
v___x_1703_ = l_Lean_Options_empty;
v___x_1704_ = 0;
v___x_1705_ = ((lean_object*)(l_main___closed__17));
v___x_1706_ = 2;
v___x_1707_ = lean_box(1);
v___x_1708_ = l_Lean_importModules(v___x_1702_, v___x_1703_, v___x_1704_, v___x_1705_, v___x_1699_, v___x_1699_, v___x_1706_, v___x_1707_);
if (lean_obj_tag(v___x_1708_) == 0)
{
lean_object* v_a_1709_; lean_object* v___x_1710_; lean_object* v_a_1711_; lean_object* v___x_1712_; lean_object* v_moduleNames_1713_; lean_object* v___x_1714_; lean_object* v___x_1715_; lean_object* v___x_1716_; lean_object* v___x_1717_; lean_object* v___x_1718_; lean_object* v___x_1719_; lean_object* v___x_1720_; lean_object* v___x_1721_; lean_object* v___x_1722_; lean_object* v___x_1723_; lean_object* v___x_1724_; lean_object* v___x_1725_; lean_object* v___x_1726_; lean_object* v___x_1727_; lean_object* v___x_1728_; lean_object* v___x_1729_; lean_object* v___x_1730_; 
v_a_1709_ = lean_ctor_get(v___x_1708_, 0);
lean_inc_n(v_a_1709_, 2);
lean_dec_ref_known(v___x_1708_, 1);
v___x_1710_ = l_main___lam__0();
v_a_1711_ = lean_ctor_get(v___x_1710_, 0);
lean_inc(v_a_1711_);
lean_dec_ref(v___x_1710_);
v___x_1712_ = l_Lean_Environment_header(v_a_1709_);
v_moduleNames_1713_ = lean_ctor_get(v___x_1712_, 4);
lean_inc_ref(v_moduleNames_1713_);
lean_dec_ref(v___x_1712_);
v___x_1714_ = ((lean_object*)(l_main___closed__18));
v___x_1715_ = lean_nat_sub(v_a_1711_, v_a_1698_);
lean_dec(v_a_1711_);
v___x_1716_ = l_Nat_reprFast(v___x_1715_);
v___x_1717_ = lean_string_append(v___x_1714_, v___x_1716_);
lean_dec_ref(v___x_1716_);
v___x_1718_ = ((lean_object*)(l_main___closed__19));
v___x_1719_ = lean_string_append(v___x_1717_, v___x_1718_);
v___x_1720_ = lean_array_get_size(v_moduleNames_1713_);
v___x_1721_ = l_Nat_reprFast(v___x_1720_);
v___x_1722_ = lean_string_append(v___x_1719_, v___x_1721_);
lean_dec_ref(v___x_1721_);
v___x_1723_ = ((lean_object*)(l_main___closed__20));
v___x_1724_ = lean_string_append(v___x_1722_, v___x_1723_);
v___x_1725_ = l_Lean_Environment_constants(v_a_1709_);
v___x_1726_ = l_Lean_SMap_toList___at___00__private_Lean_Elab_DocString_Builtin_0__Lean_Doc_getQualified_spec__1___redArg(v___x_1725_);
lean_dec_ref(v___x_1725_);
v___x_1727_ = l_List_lengthTR___redArg(v___x_1726_);
lean_dec(v___x_1726_);
v___x_1728_ = l_Nat_reprFast(v___x_1727_);
v___x_1729_ = lean_string_append(v___x_1724_, v___x_1728_);
lean_dec_ref(v___x_1728_);
v___x_1730_ = l_out(v___x_1729_);
if (lean_obj_tag(v___x_1730_) == 0)
{
lean_object* v___x_1731_; lean_object* v___x_1732_; lean_object* v___x_1733_; 
lean_dec_ref_known(v___x_1730_, 1);
v___x_1731_ = ((lean_object*)(l_main___closed__22));
v___x_1732_ = ((lean_object*)(l_main___closed__23));
lean_inc(v___y_1693_);
lean_inc(v_a_1709_);
v___x_1733_ = l_closureLoop(v_a_1709_, v___x_1732_, v___y_1693_);
if (lean_obj_tag(v___x_1733_) == 0)
{
lean_object* v_a_1734_; lean_object* v___x_1735_; 
v_a_1734_ = lean_ctor_get(v___x_1733_, 0);
lean_inc(v_a_1734_);
lean_dec_ref_known(v___x_1733_, 1);
v___x_1735_ = lean_obj_once(&l_main___closed__27, &l_main___closed__27_once, _init_l_main___closed__27);
if (lean_obj_tag(v_a_1734_) == 0)
{
lean_object* v_size_1736_; 
v_size_1736_ = lean_ctor_get(v_a_1734_, 0);
lean_inc(v_size_1736_);
v___y_1650_ = v_moduleNames_1713_;
v___y_1651_ = v_a_1698_;
v___y_1652_ = v___x_1700_;
v___y_1653_ = v___y_1692_;
v___y_1654_ = v___y_1693_;
v___y_1655_ = v___y_1695_;
v___y_1656_ = v___y_1694_;
v___y_1657_ = v___y_1696_;
v___y_1658_ = v___x_1704_;
v___y_1659_ = v___x_1735_;
v___y_1660_ = v___x_1699_;
v___y_1661_ = v___x_1701_;
v___y_1662_ = v_a_1709_;
v___y_1663_ = v___x_1731_;
v___y_1664_ = v_a_1734_;
v___y_1665_ = v_size_1736_;
goto v___jp_1649_;
}
else
{
v___y_1650_ = v_moduleNames_1713_;
v___y_1651_ = v_a_1698_;
v___y_1652_ = v___x_1700_;
v___y_1653_ = v___y_1692_;
v___y_1654_ = v___y_1693_;
v___y_1655_ = v___y_1695_;
v___y_1656_ = v___y_1694_;
v___y_1657_ = v___y_1696_;
v___y_1658_ = v___x_1704_;
v___y_1659_ = v___x_1735_;
v___y_1660_ = v___x_1699_;
v___y_1661_ = v___x_1701_;
v___y_1662_ = v_a_1709_;
v___y_1663_ = v___x_1731_;
v___y_1664_ = v_a_1734_;
v___y_1665_ = v___x_1344_;
goto v___jp_1649_;
}
}
else
{
lean_object* v_a_1737_; lean_object* v___x_1739_; uint8_t v_isShared_1740_; uint8_t v_isSharedCheck_1744_; 
lean_dec_ref(v_moduleNames_1713_);
lean_dec(v_a_1709_);
lean_dec(v_a_1698_);
lean_dec(v___y_1696_);
lean_dec_ref(v___y_1695_);
lean_dec(v___y_1694_);
lean_dec(v___y_1693_);
v_a_1737_ = lean_ctor_get(v___x_1733_, 0);
v_isSharedCheck_1744_ = !lean_is_exclusive(v___x_1733_);
if (v_isSharedCheck_1744_ == 0)
{
v___x_1739_ = v___x_1733_;
v_isShared_1740_ = v_isSharedCheck_1744_;
goto v_resetjp_1738_;
}
else
{
lean_inc(v_a_1737_);
lean_dec(v___x_1733_);
v___x_1739_ = lean_box(0);
v_isShared_1740_ = v_isSharedCheck_1744_;
goto v_resetjp_1738_;
}
v_resetjp_1738_:
{
lean_object* v___x_1742_; 
if (v_isShared_1740_ == 0)
{
v___x_1742_ = v___x_1739_;
goto v_reusejp_1741_;
}
else
{
lean_object* v_reuseFailAlloc_1743_; 
v_reuseFailAlloc_1743_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1743_, 0, v_a_1737_);
v___x_1742_ = v_reuseFailAlloc_1743_;
goto v_reusejp_1741_;
}
v_reusejp_1741_:
{
return v___x_1742_;
}
}
}
}
else
{
lean_object* v_a_1745_; lean_object* v___x_1747_; uint8_t v_isShared_1748_; uint8_t v_isSharedCheck_1752_; 
lean_dec_ref(v_moduleNames_1713_);
lean_dec(v_a_1709_);
lean_dec(v_a_1698_);
lean_dec(v___y_1696_);
lean_dec_ref(v___y_1695_);
lean_dec(v___y_1694_);
lean_dec(v___y_1693_);
v_a_1745_ = lean_ctor_get(v___x_1730_, 0);
v_isSharedCheck_1752_ = !lean_is_exclusive(v___x_1730_);
if (v_isSharedCheck_1752_ == 0)
{
v___x_1747_ = v___x_1730_;
v_isShared_1748_ = v_isSharedCheck_1752_;
goto v_resetjp_1746_;
}
else
{
lean_inc(v_a_1745_);
lean_dec(v___x_1730_);
v___x_1747_ = lean_box(0);
v_isShared_1748_ = v_isSharedCheck_1752_;
goto v_resetjp_1746_;
}
v_resetjp_1746_:
{
lean_object* v___x_1750_; 
if (v_isShared_1748_ == 0)
{
v___x_1750_ = v___x_1747_;
goto v_reusejp_1749_;
}
else
{
lean_object* v_reuseFailAlloc_1751_; 
v_reuseFailAlloc_1751_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1751_, 0, v_a_1745_);
v___x_1750_ = v_reuseFailAlloc_1751_;
goto v_reusejp_1749_;
}
v_reusejp_1749_:
{
return v___x_1750_;
}
}
}
}
else
{
lean_object* v_a_1753_; lean_object* v___x_1755_; uint8_t v_isShared_1756_; uint8_t v_isSharedCheck_1760_; 
lean_dec(v_a_1698_);
lean_dec(v___y_1696_);
lean_dec_ref(v___y_1695_);
lean_dec(v___y_1694_);
lean_dec(v___y_1693_);
v_a_1753_ = lean_ctor_get(v___x_1708_, 0);
v_isSharedCheck_1760_ = !lean_is_exclusive(v___x_1708_);
if (v_isSharedCheck_1760_ == 0)
{
v___x_1755_ = v___x_1708_;
v_isShared_1756_ = v_isSharedCheck_1760_;
goto v_resetjp_1754_;
}
else
{
lean_inc(v_a_1753_);
lean_dec(v___x_1708_);
v___x_1755_ = lean_box(0);
v_isShared_1756_ = v_isSharedCheck_1760_;
goto v_resetjp_1754_;
}
v_resetjp_1754_:
{
lean_object* v___x_1758_; 
if (v_isShared_1756_ == 0)
{
v___x_1758_ = v___x_1755_;
goto v_reusejp_1757_;
}
else
{
lean_object* v_reuseFailAlloc_1759_; 
v_reuseFailAlloc_1759_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1759_, 0, v_a_1753_);
v___x_1758_ = v_reuseFailAlloc_1759_;
goto v_reusejp_1757_;
}
v_reusejp_1757_:
{
return v___x_1758_;
}
}
}
}
v___jp_1761_:
{
size_t v_sz_1764_; size_t v___x_1765_; lean_object* v___x_1766_; lean_object* v___x_1767_; lean_object* v___x_1768_; uint8_t v___x_1769_; 
v_sz_1764_ = lean_array_size(v___y_1763_);
v___x_1765_ = ((size_t)0ULL);
v___x_1766_ = l___private_Init_Data_Array_Basic_0__Array_mapMUnsafe_map___at___00main_spec__0(v_sz_1764_, v___x_1765_, v___y_1763_);
v___x_1767_ = lean_box(1);
v___x_1768_ = lean_array_get_size(v___x_1766_);
v___x_1769_ = lean_nat_dec_lt(v___x_1344_, v___x_1768_);
if (v___x_1769_ == 0)
{
v___y_1692_ = v___x_1765_;
v___y_1693_ = v___x_1767_;
v___y_1694_ = v___y_1762_;
v___y_1695_ = v___x_1766_;
v___y_1696_ = v___x_1767_;
goto v___jp_1691_;
}
else
{
size_t v___x_1770_; lean_object* v___x_1771_; 
v___x_1770_ = lean_usize_of_nat(v___x_1768_);
v___x_1771_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00Lean_mkStateFromImportedEntries___at___00__private_Lean_LibrarySuggestions_SineQuaNon_0__Lean_LibrarySuggestions_SineQuaNon_initFn_00___x40_Lean_LibrarySuggestions_SineQuaNon_830398421____hygCtx___hyg_2__spec__0_spec__0(v___x_1766_, v___x_1765_, v___x_1770_, v___x_1767_);
v___y_1692_ = v___x_1765_;
v___y_1693_ = v___x_1767_;
v___y_1694_ = v___y_1762_;
v___y_1695_ = v___x_1766_;
v___y_1696_ = v___x_1771_;
goto v___jp_1691_;
}
}
v___jp_1773_:
{
lean_object* v___x_1775_; 
v___x_1775_ = l_IO_FS_lines(v___x_1772_);
lean_dec(v___x_1772_);
if (lean_obj_tag(v___x_1775_) == 0)
{
lean_object* v_a_1776_; lean_object* v___x_1777_; lean_object* v___x_1778_; uint8_t v___x_1779_; 
v_a_1776_ = lean_ctor_get(v___x_1775_, 0);
lean_inc(v_a_1776_);
lean_dec_ref_known(v___x_1775_, 1);
v___x_1777_ = lean_array_get_size(v_a_1776_);
v___x_1778_ = ((lean_object*)(l_main___closed__28));
v___x_1779_ = lean_nat_dec_lt(v___x_1344_, v___x_1777_);
if (v___x_1779_ == 0)
{
lean_dec(v_a_1776_);
v___y_1762_ = v___y_1774_;
v___y_1763_ = v___x_1778_;
goto v___jp_1761_;
}
else
{
size_t v___x_1780_; size_t v___x_1781_; lean_object* v___x_1782_; 
v___x_1780_ = ((size_t)0ULL);
v___x_1781_ = lean_usize_of_nat(v___x_1777_);
v___x_1782_ = l___private_Init_Data_Array_Basic_0__Array_foldlMUnsafe_fold___at___00main_spec__13(v_a_1776_, v___x_1780_, v___x_1781_, v___x_1778_);
lean_dec(v_a_1776_);
v___y_1762_ = v___y_1774_;
v___y_1763_ = v___x_1782_;
goto v___jp_1761_;
}
}
else
{
lean_object* v_a_1783_; lean_object* v___x_1785_; uint8_t v_isShared_1786_; uint8_t v_isSharedCheck_1790_; 
lean_dec(v___y_1774_);
v_a_1783_ = lean_ctor_get(v___x_1775_, 0);
v_isSharedCheck_1790_ = !lean_is_exclusive(v___x_1775_);
if (v_isSharedCheck_1790_ == 0)
{
v___x_1785_ = v___x_1775_;
v_isShared_1786_ = v_isSharedCheck_1790_;
goto v_resetjp_1784_;
}
else
{
lean_inc(v_a_1783_);
lean_dec(v___x_1775_);
v___x_1785_ = lean_box(0);
v_isShared_1786_ = v_isSharedCheck_1790_;
goto v_resetjp_1784_;
}
v_resetjp_1784_:
{
lean_object* v___x_1788_; 
if (v_isShared_1786_ == 0)
{
v___x_1788_ = v___x_1785_;
goto v_reusejp_1787_;
}
else
{
lean_object* v_reuseFailAlloc_1789_; 
v_reuseFailAlloc_1789_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1789_, 0, v_a_1783_);
v___x_1788_ = v_reuseFailAlloc_1789_;
goto v_reusejp_1787_;
}
v_reusejp_1787_:
{
return v___x_1788_;
}
}
}
}
v___jp_1791_:
{
lean_object* v___x_1792_; 
v___x_1792_ = lean_box(0);
v___y_1774_ = v___x_1792_;
goto v___jp_1773_;
}
v___jp_1793_:
{
lean_object* v___x_1794_; 
v___x_1794_ = lean_box(0);
v___y_1774_ = v___x_1794_;
goto v___jp_1773_;
}
}
else
{
lean_object* v_a_1804_; lean_object* v___x_1806_; uint8_t v_isShared_1807_; uint8_t v_isSharedCheck_1811_; 
lean_dec(v_args_1272_);
v_a_1804_ = lean_ctor_get(v___x_1343_, 0);
v_isSharedCheck_1811_ = !lean_is_exclusive(v___x_1343_);
if (v_isSharedCheck_1811_ == 0)
{
v___x_1806_ = v___x_1343_;
v_isShared_1807_ = v_isSharedCheck_1811_;
goto v_resetjp_1805_;
}
else
{
lean_inc(v_a_1804_);
lean_dec(v___x_1343_);
v___x_1806_ = lean_box(0);
v_isShared_1807_ = v_isSharedCheck_1811_;
goto v_resetjp_1805_;
}
v_resetjp_1805_:
{
lean_object* v___x_1809_; 
if (v_isShared_1807_ == 0)
{
v___x_1809_ = v___x_1806_;
goto v_reusejp_1808_;
}
else
{
lean_object* v_reuseFailAlloc_1810_; 
v_reuseFailAlloc_1810_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1810_, 0, v_a_1804_);
v___x_1809_ = v_reuseFailAlloc_1810_;
goto v_reusejp_1808_;
}
v_reusejp_1808_:
{
return v___x_1809_;
}
}
}
}
else
{
lean_object* v_a_1812_; lean_object* v___x_1814_; uint8_t v_isShared_1815_; uint8_t v_isSharedCheck_1819_; 
lean_dec(v_args_1272_);
v_a_1812_ = lean_ctor_get(v___x_1340_, 0);
v_isSharedCheck_1819_ = !lean_is_exclusive(v___x_1340_);
if (v_isSharedCheck_1819_ == 0)
{
v___x_1814_ = v___x_1340_;
v_isShared_1815_ = v_isSharedCheck_1819_;
goto v_resetjp_1813_;
}
else
{
lean_inc(v_a_1812_);
lean_dec(v___x_1340_);
v___x_1814_ = lean_box(0);
v_isShared_1815_ = v_isSharedCheck_1819_;
goto v_resetjp_1813_;
}
v_resetjp_1813_:
{
lean_object* v___x_1817_; 
if (v_isShared_1815_ == 0)
{
v___x_1817_ = v___x_1814_;
goto v_reusejp_1816_;
}
else
{
lean_object* v_reuseFailAlloc_1818_; 
v_reuseFailAlloc_1818_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1818_, 0, v_a_1812_);
v___x_1817_ = v_reuseFailAlloc_1818_;
goto v_reusejp_1816_;
}
v_reusejp_1816_:
{
return v___x_1817_;
}
}
}
v___jp_1274_:
{
lean_object* v___x_1278_; lean_object* v_a_1279_; lean_object* v___x_1280_; lean_object* v___x_1281_; lean_object* v___x_1282_; lean_object* v___x_1283_; lean_object* v___x_1284_; lean_object* v___x_1285_; lean_object* v___x_1286_; lean_object* v___x_1287_; lean_object* v___x_1288_; lean_object* v___x_1289_; lean_object* v___x_1290_; 
v___x_1278_ = l_main___lam__0();
v_a_1279_ = lean_ctor_get(v___x_1278_, 0);
lean_inc(v_a_1279_);
lean_dec_ref(v___x_1278_);
v___x_1280_ = ((lean_object*)(l_main___closed__0));
v___x_1281_ = l_Nat_reprFast(v___y_1277_);
v___x_1282_ = lean_string_append(v___x_1280_, v___x_1281_);
lean_dec_ref(v___x_1281_);
v___x_1283_ = ((lean_object*)(l_main___closed__1));
v___x_1284_ = lean_string_append(v___x_1282_, v___x_1283_);
v___x_1285_ = lean_nat_sub(v_a_1279_, v___y_1276_);
lean_dec(v___y_1276_);
lean_dec(v_a_1279_);
v___x_1286_ = l_Nat_reprFast(v___x_1285_);
v___x_1287_ = lean_string_append(v___x_1284_, v___x_1286_);
lean_dec_ref(v___x_1286_);
v___x_1288_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__7_spec__7___closed__5));
v___x_1289_ = lean_string_append(v___x_1287_, v___x_1288_);
v___x_1290_ = l_out(v___x_1289_);
if (lean_obj_tag(v___x_1290_) == 0)
{
lean_object* v___x_1292_; uint8_t v_isShared_1293_; uint8_t v_isSharedCheck_1298_; 
v_isSharedCheck_1298_ = !lean_is_exclusive(v___x_1290_);
if (v_isSharedCheck_1298_ == 0)
{
lean_object* v_unused_1299_; 
v_unused_1299_ = lean_ctor_get(v___x_1290_, 0);
lean_dec(v_unused_1299_);
v___x_1292_ = v___x_1290_;
v_isShared_1293_ = v_isSharedCheck_1298_;
goto v_resetjp_1291_;
}
else
{
lean_dec(v___x_1290_);
v___x_1292_ = lean_box(0);
v_isShared_1293_ = v_isSharedCheck_1298_;
goto v_resetjp_1291_;
}
v_resetjp_1291_:
{
lean_object* v___x_1294_; lean_object* v___x_1296_; 
v___x_1294_ = lean_box_uint32(v___y_1275_);
if (v_isShared_1293_ == 0)
{
lean_ctor_set(v___x_1292_, 0, v___x_1294_);
v___x_1296_ = v___x_1292_;
goto v_reusejp_1295_;
}
else
{
lean_object* v_reuseFailAlloc_1297_; 
v_reuseFailAlloc_1297_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1297_, 0, v___x_1294_);
v___x_1296_ = v_reuseFailAlloc_1297_;
goto v_reusejp_1295_;
}
v_reusejp_1295_:
{
return v___x_1296_;
}
}
}
else
{
lean_object* v_a_1300_; lean_object* v___x_1302_; uint8_t v_isShared_1303_; uint8_t v_isSharedCheck_1307_; 
v_a_1300_ = lean_ctor_get(v___x_1290_, 0);
v_isSharedCheck_1307_ = !lean_is_exclusive(v___x_1290_);
if (v_isSharedCheck_1307_ == 0)
{
v___x_1302_ = v___x_1290_;
v_isShared_1303_ = v_isSharedCheck_1307_;
goto v_resetjp_1301_;
}
else
{
lean_inc(v_a_1300_);
lean_dec(v___x_1290_);
v___x_1302_ = lean_box(0);
v_isShared_1303_ = v_isSharedCheck_1307_;
goto v_resetjp_1301_;
}
v_resetjp_1301_:
{
lean_object* v___x_1305_; 
if (v_isShared_1303_ == 0)
{
v___x_1305_ = v___x_1302_;
goto v_reusejp_1304_;
}
else
{
lean_object* v_reuseFailAlloc_1306_; 
v_reuseFailAlloc_1306_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1306_, 0, v_a_1300_);
v___x_1305_ = v_reuseFailAlloc_1306_;
goto v_reusejp_1304_;
}
v_reusejp_1304_:
{
return v___x_1305_;
}
}
}
}
v___jp_1308_:
{
lean_object* v___x_1312_; lean_object* v___x_1313_; 
v___x_1312_ = ((lean_object*)(l_main___closed__2));
v___x_1313_ = l_out(v___x_1312_);
if (lean_obj_tag(v___x_1313_) == 0)
{
lean_dec_ref_known(v___x_1313_, 1);
v___y_1275_ = v___y_1309_;
v___y_1276_ = v___y_1310_;
v___y_1277_ = v___y_1311_;
goto v___jp_1274_;
}
else
{
lean_object* v_a_1314_; lean_object* v___x_1316_; uint8_t v_isShared_1317_; uint8_t v_isSharedCheck_1321_; 
lean_dec(v___y_1311_);
lean_dec(v___y_1310_);
v_a_1314_ = lean_ctor_get(v___x_1313_, 0);
v_isSharedCheck_1321_ = !lean_is_exclusive(v___x_1313_);
if (v_isSharedCheck_1321_ == 0)
{
v___x_1316_ = v___x_1313_;
v_isShared_1317_ = v_isSharedCheck_1321_;
goto v_resetjp_1315_;
}
else
{
lean_inc(v_a_1314_);
lean_dec(v___x_1313_);
v___x_1316_ = lean_box(0);
v_isShared_1317_ = v_isSharedCheck_1321_;
goto v_resetjp_1315_;
}
v_resetjp_1315_:
{
lean_object* v___x_1319_; 
if (v_isShared_1317_ == 0)
{
v___x_1319_ = v___x_1316_;
goto v_reusejp_1318_;
}
else
{
lean_object* v_reuseFailAlloc_1320_; 
v_reuseFailAlloc_1320_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1320_, 0, v_a_1314_);
v___x_1319_ = v_reuseFailAlloc_1320_;
goto v_reusejp_1318_;
}
v_reusejp_1318_:
{
return v___x_1319_;
}
}
}
}
v___jp_1322_:
{
lean_object* v___x_1328_; lean_object* v___x_1329_; 
v___x_1328_ = lean_string_append(v___y_1325_, v___y_1327_);
v___x_1329_ = l_out(v___x_1328_);
if (lean_obj_tag(v___x_1329_) == 0)
{
lean_dec_ref_known(v___x_1329_, 1);
v___y_1275_ = v___y_1323_;
v___y_1276_ = v___y_1324_;
v___y_1277_ = v___y_1326_;
goto v___jp_1274_;
}
else
{
lean_object* v_a_1330_; lean_object* v___x_1332_; uint8_t v_isShared_1333_; uint8_t v_isSharedCheck_1337_; 
lean_dec(v___y_1326_);
lean_dec(v___y_1324_);
v_a_1330_ = lean_ctor_get(v___x_1329_, 0);
v_isSharedCheck_1337_ = !lean_is_exclusive(v___x_1329_);
if (v_isSharedCheck_1337_ == 0)
{
v___x_1332_ = v___x_1329_;
v_isShared_1333_ = v_isSharedCheck_1337_;
goto v_resetjp_1331_;
}
else
{
lean_inc(v_a_1330_);
lean_dec(v___x_1329_);
v___x_1332_ = lean_box(0);
v_isShared_1333_ = v_isSharedCheck_1337_;
goto v_resetjp_1331_;
}
v_resetjp_1331_:
{
lean_object* v___x_1335_; 
if (v_isShared_1333_ == 0)
{
v___x_1335_ = v___x_1332_;
goto v_reusejp_1334_;
}
else
{
lean_object* v_reuseFailAlloc_1336_; 
v_reuseFailAlloc_1336_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1336_, 0, v_a_1330_);
v___x_1335_ = v_reuseFailAlloc_1336_;
goto v_reusejp_1334_;
}
v_reusejp_1334_:
{
return v___x_1335_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_main___boxed(lean_object* v_args_1820_, lean_object* v_a_1821_){
_start:
{
lean_object* v_res_1822_; 
v_res_1822_ = _lean_main(v_args_1820_);
return v_res_1822_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00main_spec__1(lean_object* v_a_1823_, lean_object* v_a_1824_, lean_object* v_range_1825_, lean_object* v_b_1826_, lean_object* v_i_1827_, lean_object* v_hs_1828_, lean_object* v_hl_1829_){
_start:
{
lean_object* v___x_1831_; 
v___x_1831_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00main_spec__1___redArg(v_a_1823_, v_a_1824_, v_range_1825_, v_b_1826_, v_i_1827_);
return v___x_1831_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00main_spec__1___boxed(lean_object* v_a_1832_, lean_object* v_a_1833_, lean_object* v_range_1834_, lean_object* v_b_1835_, lean_object* v_i_1836_, lean_object* v_hs_1837_, lean_object* v_hl_1838_, lean_object* v___y_1839_){
_start:
{
lean_object* v_res_1840_; 
v_res_1840_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00main_spec__1(v_a_1832_, v_a_1833_, v_range_1834_, v_b_1835_, v_i_1836_, v_hs_1837_, v_hl_1838_);
lean_dec_ref(v_range_1834_);
return v_res_1840_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00main_spec__2(lean_object* v_as_1841_, lean_object* v_as_x27_1842_, lean_object* v_b_1843_, lean_object* v_a_1844_){
_start:
{
lean_object* v___x_1846_; 
v___x_1846_ = l_List_forIn_x27_loop___at___00main_spec__2___redArg(v_as_x27_1842_, v_b_1843_);
return v___x_1846_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00main_spec__2___boxed(lean_object* v_as_1847_, lean_object* v_as_x27_1848_, lean_object* v_b_1849_, lean_object* v_a_1850_, lean_object* v___y_1851_){
_start:
{
lean_object* v_res_1852_; 
v_res_1852_ = l_List_forIn_x27_loop___at___00main_spec__2(v_as_1847_, v_as_x27_1848_, v_b_1849_, v_a_1850_);
lean_dec(v_as_x27_1848_);
lean_dec(v_as_1847_);
return v_res_1852_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00main_spec__3(lean_object* v_a_1853_, lean_object* v_as_1854_, lean_object* v_as_x27_1855_, lean_object* v_b_1856_, lean_object* v_a_1857_){
_start:
{
lean_object* v___x_1859_; 
v___x_1859_ = l_List_forIn_x27_loop___at___00main_spec__3___redArg(v_a_1853_, v_as_x27_1855_, v_b_1856_);
return v___x_1859_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00main_spec__3___boxed(lean_object* v_a_1860_, lean_object* v_as_1861_, lean_object* v_as_x27_1862_, lean_object* v_b_1863_, lean_object* v_a_1864_, lean_object* v___y_1865_){
_start:
{
lean_object* v_res_1866_; 
v_res_1866_ = l_List_forIn_x27_loop___at___00main_spec__3(v_a_1860_, v_as_1861_, v_as_x27_1862_, v_b_1863_, v_a_1864_);
lean_dec(v_as_x27_1862_);
lean_dec(v_as_1861_);
return v_res_1866_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00main_spec__5(lean_object* v_a_1867_, lean_object* v_range_1868_, lean_object* v_b_1869_, lean_object* v_i_1870_, lean_object* v_hs_1871_, lean_object* v_hl_1872_){
_start:
{
lean_object* v___x_1874_; 
v___x_1874_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00main_spec__5___redArg(v_a_1867_, v_range_1868_, v_b_1869_, v_i_1870_);
return v___x_1874_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00main_spec__5___boxed(lean_object* v_a_1875_, lean_object* v_range_1876_, lean_object* v_b_1877_, lean_object* v_i_1878_, lean_object* v_hs_1879_, lean_object* v_hl_1880_, lean_object* v___y_1881_){
_start:
{
lean_object* v_res_1882_; 
v_res_1882_ = l___private_Init_Data_Range_Basic_0__Std_Legacy_Range_forIn_x27_loop___at___00main_spec__5(v_a_1875_, v_range_1876_, v_b_1877_, v_i_1878_, v_hs_1879_, v_hl_1880_);
lean_dec_ref(v_range_1876_);
return v_res_1882_;
}
}
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_Lean(uint8_t builtin);
void lean_initialize();
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Replay(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
lean_initialize();
res = initialize_Init(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Lean(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__7_spec__7___closed__7___boxed__const__1 = _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__7_spec__7___closed__7___boxed__const__1();
lean_mark_persistent(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__7_spec__7___closed__7___boxed__const__1);
return lean_io_result_mk_ok(lean_box(0));
}
char ** lean_setup_args(int argc, char ** argv);
#if defined(WIN32) || defined(_WIN32)
#include <windows.h>
#endif
lean_object* run_main(int argc, char ** argv) {
    lean_object* in = lean_box(0);
    int i = argc;
    while (i > 1) {
      lean_object* n;
      i--;
      n = lean_alloc_ctor(1,2,0); lean_ctor_set(n, 0, lean_mk_string(argv[i])); lean_ctor_set(n, 1, in);
      in = n;
    }
    return _lean_main(in);
}
int main(int argc, char ** argv) {
#if defined(WIN32) || defined(_WIN32)
  SetErrorMode(SEM_FAILCRITICALERRORS);
  SetConsoleOutputCP(CP_UTF8);
#endif
  lean_object* res;
  argv = lean_setup_args(argc, argv);
  res = initialize_Replay(1 /* builtin */);
  lean_io_mark_end_initialization();
  if (lean_io_result_is_ok(res)) {
    lean_dec_ref(res);
    lean_init_task_manager();
    res = lean_run_main(&run_main, argc, argv);
  }
  lean_finalize_task_manager();
  if (lean_io_result_is_ok(res)) {
    int ret = lean_unbox_uint32(lean_io_result_get_value(res));
    lean_dec_ref(res);
    return ret;
  } else {
    lean_io_result_show_error(res);
    lean_dec_ref(res);
    return 1;
  }
}
#ifdef __cplusplus
}
#endif
