// Lean compiler output
// Module: BoxEval
// Imports: public import Init public meta import Init public import Erdos883.AsymSpec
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
lean_object* lp_mathlib_Nat_cast___at___00Mathlib_Tactic_Linarith_SimplexAlgorithm_postprocess_spec__0(lean_object*);
lean_object* l_Rat_div(lean_object*, lean_object*);
lean_object* lp_erdos883_Erdos883_Asym_Box_buildExplicit(lean_object*, lean_object*, uint8_t, lean_object*, uint8_t);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lp_erdos883_Erdos883_Asym_Box_slackPv(lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_Rat_blt(lean_object*, lean_object*);
uint8_t l_Rat_instDecidableLe(lean_object*, lean_object*);
extern lean_object* lp_erdos883_Erdos883_Asym_Box_VALS;
lean_object* lp_erdos883_Erdos883_Asym_Box_cumL(lean_object*, lean_object*, lean_object*);
lean_object* l_List_reverse___redArg(lean_object*);
lean_object* l_Int_repr(lean_object*);
lean_object* lean_string_append(lean_object*, lean_object*);
lean_object* l_Nat_reprFast(lean_object*);
lean_object* l_String_intercalate(lean_object*, lean_object*);
size_t lean_usize_add(size_t, size_t);
uint8_t lean_usize_dec_lt(size_t, size_t);
lean_object* lean_get_stdout();
lean_object* lean_array_uget_borrowed(lean_object*, size_t);
lean_object* l_String_splitOnAux(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* lean_array_mk(lean_object*);
lean_object* lean_array_get_borrowed(lean_object*, lean_object*, lean_object*);
lean_object* lean_string_utf8_byte_size(lean_object*);
lean_object* l_String_Slice_toNat_x21(lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
uint8_t lean_nat_dec_lt(lean_object*, lean_object*);
extern lean_object* l_instInhabitedRat;
extern lean_object* lp_erdos883_Erdos883_Asym_Box_boxes;
lean_object* l_Rat_mul(lean_object*, lean_object*);
uint8_t lp_erdos883_Erdos883_Asym_Box_isStrip(lean_object*);
uint8_t lean_string_dec_eq(lean_object*, lean_object*);
double l_Float_ofInt(lean_object*);
double lean_float_of_nat(lean_object*);
double lean_float_div(double, double);
lean_object* lean_float_to_string(double);
lean_object* lp_batteries_IO_println___at___00Batteries_Tactic_Lint_lintCore_spec__3(lean_object*);
extern lean_object* lp_erdos883_Erdos883_Asym_Box_options;
lean_object* lean_array_get(lean_object*, lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_io_mono_ms_now();
lean_object* l_List_lengthTR___redArg(lean_object*);
lean_object* l_List_get_x21Internal___redArg(lean_object*, lean_object*, lean_object*);
extern lean_object* lp_erdos883_Erdos883_Asym_plateaus;
extern lean_object* lp_erdos883_Erdos883_Asym_K1;
lean_object* l_List_getD___redArg(lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* l_List_drop___redArg(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l___private_Init_Data_List_Impl_0__List_takeTR_go___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_IO_FS_lines(lean_object*);
size_t lean_array_size(lean_object*);
uint8_t l_List_elem___at___00__private_Lean_Meta_Tactic_Grind_EMatchTheorem_0__Lean_Meta_Grind_ppParamsAt_spec__0(lean_object*, lean_object*);
static const lean_string_object l_kindStr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "TU"};
static const lean_object* l_kindStr___closed__0 = (const lean_object*)&l_kindStr___closed__0_value;
static const lean_string_object l_kindStr___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "UU"};
static const lean_object* l_kindStr___closed__1 = (const lean_object*)&l_kindStr___closed__1_value;
LEAN_EXPORT lean_object* l_kindStr(uint8_t);
LEAN_EXPORT lean_object* l_kindStr___boxed(lean_object*);
static const lean_string_object l_ratStr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "/"};
static const lean_object* l_ratStr___closed__0 = (const lean_object*)&l_ratStr___closed__0_value;
LEAN_EXPORT lean_object* l_ratStr(lean_object*);
LEAN_EXPORT double l_ratFloat(lean_object*);
LEAN_EXPORT lean_object* l_ratFloat___boxed(lean_object*);
static lean_once_cell_t l_List_forIn_x27_loop___at___00bestAt_spec__0___redArg___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_forIn_x27_loop___at___00bestAt_spec__0___redArg___closed__0;
static lean_once_cell_t l_List_forIn_x27_loop___at___00bestAt_spec__0___redArg___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_forIn_x27_loop___at___00bestAt_spec__0___redArg___closed__1;
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00bestAt_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00bestAt_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_bestAt___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_bestAt___closed__0 = (const lean_object*)&l_bestAt___closed__0_value;
static const lean_ctor_object l_bestAt___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)&l_bestAt___closed__0_value)}};
static const lean_object* l_bestAt___closed__1 = (const lean_object*)&l_bestAt___closed__1_value;
LEAN_EXPORT lean_object* l_bestAt(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00bestAt_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00bestAt_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_fmtBest___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "none"};
static const lean_object* l_fmtBest___closed__0 = (const lean_object*)&l_fmtBest___closed__0_value;
static const lean_string_object l_fmtBest___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = " "};
static const lean_object* l_fmtBest___closed__1 = (const lean_object*)&l_fmtBest___closed__1_value;
LEAN_EXPORT lean_object* l_fmtBest(lean_object*, lean_object*);
static const lean_string_object l_List_mapTR_loop___at___00litL_spec__0___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = ", "};
static const lean_object* l_List_mapTR_loop___at___00litL_spec__0___closed__0 = (const lean_object*)&l_List_mapTR_loop___at___00litL_spec__0___closed__0_value;
static const lean_string_object l_List_mapTR_loop___at___00litL_spec__0___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "("};
static const lean_object* l_List_mapTR_loop___at___00litL_spec__0___closed__1 = (const lean_object*)&l_List_mapTR_loop___at___00litL_spec__0___closed__1_value;
static const lean_string_object l_List_mapTR_loop___at___00litL_spec__0___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = ")"};
static const lean_object* l_List_mapTR_loop___at___00litL_spec__0___closed__2 = (const lean_object*)&l_List_mapTR_loop___at___00litL_spec__0___closed__2_value;
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00litL_spec__0(lean_object*, lean_object*);
static const lean_string_object l_litL___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "["};
static const lean_object* l_litL___closed__0 = (const lean_object*)&l_litL___closed__0_value;
static const lean_string_object l_litL___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "]"};
static const lean_object* l_litL___closed__1 = (const lean_object*)&l_litL___closed__1_value;
LEAN_EXPORT lean_object* l_litL(lean_object*);
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__8___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__8___closed__0;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__8___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__8___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__8___closed__1_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__8___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__8___closed__2;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__8___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__8___closed__3;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__8___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__8___closed__4;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__8___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = " HINTNONE M "};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__8___closed__5 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__8___closed__5_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__8___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = " p1 "};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__8___closed__6 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__8___closed__6_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__8___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(50) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__8___closed__7 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__8___closed__7_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__8___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(100) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__8___closed__7_value)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__8___closed__8 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__8___closed__8_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__8___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(200) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__8___closed__8_value)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__8___closed__9 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__8___closed__9_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__8___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(400) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__8___closed__9_value)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__8___closed__10 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__8___closed__10_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__8___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "1"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__8___closed__11 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__8___closed__11_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__8___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 12, .m_capacity = 12, .m_length = 11, .m_data = " HINTNEG M "};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__8___closed__12 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__8___closed__12_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__8___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = " best "};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__8___closed__13 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__8___closed__13_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__8___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 14, .m_capacity = 14, .m_length = 13, .m_data = " PASS HINT M "};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__8___closed__14 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__8___closed__14_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__8___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 13, .m_capacity = 13, .m_length = 12, .m_data = " STRIP hint "};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__8___closed__15 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__8___closed__15_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__8(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_List_forIn_x27_loop___at___00main_spec__0___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = " | M "};
static const lean_object* l_List_forIn_x27_loop___at___00main_spec__0___redArg___closed__0 = (const lean_object*)&l_List_forIn_x27_loop___at___00main_spec__0___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00main_spec__0___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00main_spec__0___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_List_forIn_x27_loop___at___00main_spec__1___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = " PASS M "};
static const lean_object* l_List_forIn_x27_loop___at___00main_spec__1___redArg___closed__0 = (const lean_object*)&l_List_forIn_x27_loop___at___00main_spec__1___redArg___closed__0_value;
static const lean_string_object l_List_forIn_x27_loop___at___00main_spec__1___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = " built "};
static const lean_object* l_List_forIn_x27_loop___at___00main_spec__1___redArg___closed__1 = (const lean_object*)&l_List_forIn_x27_loop___at___00main_spec__1___redArg___closed__1_value;
static const lean_string_object l_List_forIn_x27_loop___at___00main_spec__1___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = " pass "};
static const lean_object* l_List_forIn_x27_loop___at___00main_spec__1___redArg___closed__2 = (const lean_object*)&l_List_forIn_x27_loop___at___00main_spec__1___redArg___closed__2_value;
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00main_spec__1___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00main_spec__1___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00main_spec__2_spec__2___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(400) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00main_spec__2_spec__2___redArg___closed__0 = (const lean_object*)&l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00main_spec__2_spec__2___redArg___closed__0_value;
static const lean_ctor_object l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00main_spec__2_spec__2___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(200) << 1) | 1)),((lean_object*)&l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00main_spec__2_spec__2___redArg___closed__0_value)}};
static const lean_object* l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00main_spec__2_spec__2___redArg___closed__1 = (const lean_object*)&l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00main_spec__2_spec__2___redArg___closed__1_value;
static const lean_ctor_object l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00main_spec__2_spec__2___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(100) << 1) | 1)),((lean_object*)&l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00main_spec__2_spec__2___redArg___closed__1_value)}};
static const lean_object* l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00main_spec__2_spec__2___redArg___closed__2 = (const lean_object*)&l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00main_spec__2_spec__2___redArg___closed__2_value;
static const lean_ctor_object l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00main_spec__2_spec__2___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(50) << 1) | 1)),((lean_object*)&l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00main_spec__2_spec__2___redArg___closed__2_value)}};
static const lean_object* l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00main_spec__2_spec__2___redArg___closed__3 = (const lean_object*)&l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00main_spec__2_spec__2___redArg___closed__3_value;
static const lean_ctor_object l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00main_spec__2_spec__2___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(50) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00main_spec__2_spec__2___redArg___closed__4 = (const lean_object*)&l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00main_spec__2_spec__2___redArg___closed__4_value;
static const lean_ctor_object l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00main_spec__2_spec__2___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(100) << 1) | 1)),((lean_object*)&l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00main_spec__2_spec__2___redArg___closed__4_value)}};
static const lean_object* l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00main_spec__2_spec__2___redArg___closed__5 = (const lean_object*)&l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00main_spec__2_spec__2___redArg___closed__5_value;
static const lean_ctor_object l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00main_spec__2_spec__2___redArg___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(200) << 1) | 1)),((lean_object*)&l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00main_spec__2_spec__2___redArg___closed__5_value)}};
static const lean_object* l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00main_spec__2_spec__2___redArg___closed__6 = (const lean_object*)&l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00main_spec__2_spec__2___redArg___closed__6_value;
static const lean_ctor_object l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00main_spec__2_spec__2___redArg___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(400) << 1) | 1)),((lean_object*)&l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00main_spec__2_spec__2___redArg___closed__6_value)}};
static const lean_object* l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00main_spec__2_spec__2___redArg___closed__7 = (const lean_object*)&l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00main_spec__2_spec__2___redArg___closed__7_value;
static const lean_string_object l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00main_spec__2_spec__2___redArg___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = " FAIL"};
static const lean_object* l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00main_spec__2_spec__2___redArg___closed__8 = (const lean_object*)&l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00main_spec__2_spec__2___redArg___closed__8_value;
static const lean_string_object l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00main_spec__2_spec__2___redArg___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = " STRIP"};
static const lean_object* l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00main_spec__2_spec__2___redArg___closed__9 = (const lean_object*)&l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00main_spec__2_spec__2___redArg___closed__9_value;
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00main_spec__2_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00main_spec__2_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00main_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00main_spec__2___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00main_spec__3___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00main_spec__3___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00main_spec__4___redArg___lam__0();
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00main_spec__4___redArg___lam__0___boxed(lean_object*);
static const lean_ctor_object l_List_forIn_x27_loop___at___00main_spec__4___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l_List_forIn_x27_loop___at___00main_spec__4___redArg___closed__0 = (const lean_object*)&l_List_forIn_x27_loop___at___00main_spec__4___redArg___closed__0_value;
static const lean_string_object l_List_forIn_x27_loop___at___00main_spec__4___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "M "};
static const lean_object* l_List_forIn_x27_loop___at___00main_spec__4___redArg___closed__1 = (const lean_object*)&l_List_forIn_x27_loop___at___00main_spec__4___redArg___closed__1_value;
static const lean_string_object l_List_forIn_x27_loop___at___00main_spec__4___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 8, .m_capacity = 8, .m_length = 7, .m_data = " items "};
static const lean_object* l_List_forIn_x27_loop___at___00main_spec__4___redArg___closed__2 = (const lean_object*)&l_List_forIn_x27_loop___at___00main_spec__4___redArg___closed__2_value;
static const lean_string_object l_List_forIn_x27_loop___at___00main_spec__4___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = " buildms "};
static const lean_object* l_List_forIn_x27_loop___at___00main_spec__4___redArg___closed__3 = (const lean_object*)&l_List_forIn_x27_loop___at___00main_spec__4___redArg___closed__3_value;
static const lean_string_object l_List_forIn_x27_loop___at___00main_spec__4___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = " build+slack ms "};
static const lean_object* l_List_forIn_x27_loop___at___00main_spec__4___redArg___closed__4 = (const lean_object*)&l_List_forIn_x27_loop___at___00main_spec__4___redArg___closed__4_value;
static const lean_string_object l_List_forIn_x27_loop___at___00main_spec__4___redArg___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = " np "};
static const lean_object* l_List_forIn_x27_loop___at___00main_spec__4___redArg___closed__5 = (const lean_object*)&l_List_forIn_x27_loop___at___00main_spec__4___redArg___closed__5_value;
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00main_spec__4___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00main_spec__4___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_List_forIn_x27_loop___at___00main_spec__6___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = " PASS SEARCH M "};
static const lean_object* l_List_forIn_x27_loop___at___00main_spec__6___redArg___closed__0 = (const lean_object*)&l_List_forIn_x27_loop___at___00main_spec__6___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00main_spec__6___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00main_spec__6___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_List_forIn_x27_loop___at___00main_spec__5___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 16, .m_capacity = 16, .m_length = 15, .m_data = " PASS LADDER M "};
static const lean_object* l_List_forIn_x27_loop___at___00main_spec__5___redArg___closed__0 = (const lean_object*)&l_List_forIn_x27_loop___at___00main_spec__5___redArg___closed__0_value;
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00main_spec__5___redArg(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00main_spec__5___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__7_spec__8___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(400) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__7_spec__8___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__7_spec__8___closed__0_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__7_spec__8___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(200) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__7_spec__8___closed__0_value)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__7_spec__8___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__7_spec__8___closed__1_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__7_spec__8___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(100) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__7_spec__8___closed__1_value)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__7_spec__8___closed__2 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__7_spec__8___closed__2_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__7_spec__8___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(50) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__7_spec__8___closed__2_value)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__7_spec__8___closed__3 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__7_spec__8___closed__3_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__7_spec__8___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = " FAIL p1 "};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__7_spec__8___closed__4 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__7_spec__8___closed__4_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__7_spec__8(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__7_spec__8___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__7(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__7___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static const lean_string_object l_main___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 4, .m_capacity = 4, .m_length = 3, .m_data = "lit"};
static const lean_object* l_main___closed__0 = (const lean_object*)&l_main___closed__0_value;
static const lean_string_object l_main___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "hint"};
static const lean_object* l_main___closed__1 = (const lean_object*)&l_main___closed__1_value;
static const lean_string_object l_main___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = "ladder"};
static const lean_object* l_main___closed__2 = (const lean_object*)&l_main___closed__2_value;
static const lean_string_object l_main___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "prof"};
static const lean_object* l_main___closed__3 = (const lean_object*)&l_main___closed__3_value;
static lean_once_cell_t l_main___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_main___closed__4;
static lean_once_cell_t l_main___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_main___closed__5;
static lean_once_cell_t l_main___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_main___closed__6;
static const lean_array_object l_main___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l_main___closed__7 = (const lean_object*)&l_main___closed__7_value;
static lean_once_cell_t l_main___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_main___closed__8;
static const lean_string_object l_main___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "VALS "};
static const lean_object* l_main___closed__9 = (const lean_object*)&l_main___closed__9_value;
static lean_once_cell_t l_main___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_main___closed__10;
static lean_once_cell_t l_main___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_main___closed__11;
static lean_once_cell_t l_main___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_main___closed__12;
static lean_once_cell_t l_main___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_main___closed__13;
static lean_once_cell_t l_main___closed__14_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_main___closed__14;
static lean_once_cell_t l_main___closed__15_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_main___closed__15;
static lean_once_cell_t l_main___closed__16_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_main___closed__16;
static lean_once_cell_t l_main___closed__17_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_main___closed__17;
static lean_once_cell_t l_main___closed__18_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_main___closed__18;
static lean_once_cell_t l_main___closed__19_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_main___closed__19;
LEAN_EXPORT lean_object* _lean_main(lean_object*);
LEAN_EXPORT lean_object* l_main___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00main_spec__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00main_spec__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00main_spec__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00main_spec__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00main_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00main_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00main_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00main_spec__3___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00main_spec__4(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00main_spec__4___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00main_spec__5(lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00main_spec__5___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00main_spec__6(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00main_spec__6___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00main_spec__2_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00main_spec__2_spec__2___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_kindStr(uint8_t v_x_3_){
_start:
{
if (v_x_3_ == 0)
{
lean_object* v___x_4_; 
v___x_4_ = ((lean_object*)(l_kindStr___closed__0));
return v___x_4_;
}
else
{
lean_object* v___x_5_; 
v___x_5_ = ((lean_object*)(l_kindStr___closed__1));
return v___x_5_;
}
}
}
LEAN_EXPORT lean_object* l_kindStr___boxed(lean_object* v_x_6_){
_start:
{
uint8_t v_x_22__boxed_7_; lean_object* v_res_8_; 
v_x_22__boxed_7_ = lean_unbox(v_x_6_);
v_res_8_ = l_kindStr(v_x_22__boxed_7_);
return v_res_8_;
}
}
LEAN_EXPORT lean_object* l_ratStr(lean_object* v_q_10_){
_start:
{
lean_object* v_num_11_; lean_object* v_den_12_; lean_object* v___x_13_; lean_object* v___x_14_; lean_object* v___x_15_; lean_object* v___x_16_; lean_object* v___x_17_; 
v_num_11_ = lean_ctor_get(v_q_10_, 0);
lean_inc(v_num_11_);
v_den_12_ = lean_ctor_get(v_q_10_, 1);
lean_inc(v_den_12_);
lean_dec_ref(v_q_10_);
v___x_13_ = l_Int_repr(v_num_11_);
lean_dec(v_num_11_);
v___x_14_ = ((lean_object*)(l_ratStr___closed__0));
v___x_15_ = lean_string_append(v___x_13_, v___x_14_);
v___x_16_ = l_Nat_reprFast(v_den_12_);
v___x_17_ = lean_string_append(v___x_15_, v___x_16_);
lean_dec_ref(v___x_16_);
return v___x_17_;
}
}
LEAN_EXPORT double l_ratFloat(lean_object* v_q_18_){
_start:
{
lean_object* v_num_19_; lean_object* v_den_20_; double v___x_21_; double v___x_22_; double v___x_23_; 
v_num_19_ = lean_ctor_get(v_q_18_, 0);
lean_inc(v_num_19_);
v_den_20_ = lean_ctor_get(v_q_18_, 1);
lean_inc(v_den_20_);
lean_dec_ref(v_q_18_);
v___x_21_ = l_Float_ofInt(v_num_19_);
lean_dec(v_num_19_);
v___x_22_ = lean_float_of_nat(v_den_20_);
v___x_23_ = lean_float_div(v___x_21_, v___x_22_);
return v___x_23_;
}
}
LEAN_EXPORT lean_object* l_ratFloat___boxed(lean_object* v_q_24_){
_start:
{
double v_res_25_; lean_object* v_r_26_; 
v_res_25_ = l_ratFloat(v_q_24_);
v_r_26_ = lean_box_float(v_res_25_);
return v_r_26_;
}
}
static lean_object* _init_l_List_forIn_x27_loop___at___00bestAt_spec__0___redArg___closed__0(void){
_start:
{
lean_object* v___x_27_; lean_object* v___x_28_; 
v___x_27_ = lean_unsigned_to_nat(6u);
v___x_28_ = lp_mathlib_Nat_cast___at___00Mathlib_Tactic_Linarith_SimplexAlgorithm_postprocess_spec__0(v___x_27_);
return v___x_28_;
}
}
static lean_object* _init_l_List_forIn_x27_loop___at___00bestAt_spec__0___redArg___closed__1(void){
_start:
{
lean_object* v_nb_29_; lean_object* v___x_30_; 
v_nb_29_ = lean_unsigned_to_nat(0u);
v___x_30_ = lp_mathlib_Nat_cast___at___00Mathlib_Tactic_Linarith_SimplexAlgorithm_postprocess_spec__0(v_nb_29_);
return v___x_30_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00bestAt_spec__0___redArg(lean_object* v_nref_31_, lean_object* v_K_32_, lean_object* v_M_x27_33_, lean_object* v_thr_34_, lean_object* v_box_35_, lean_object* v_e_36_, lean_object* v_as_x27_37_, lean_object* v_b_38_){
_start:
{
if (lean_obj_tag(v_as_x27_37_) == 0)
{
lean_dec_ref(v_e_36_);
lean_dec_ref(v_box_35_);
lean_dec_ref(v_thr_34_);
lean_dec(v_M_x27_33_);
lean_dec_ref(v_K_32_);
lean_dec(v_nref_31_);
return v_b_38_;
}
else
{
lean_object* v_snd_39_; lean_object* v_head_40_; lean_object* v_snd_41_; lean_object* v_tail_42_; lean_object* v_fst_43_; lean_object* v___x_45_; uint8_t v_isShared_46_; uint8_t v_isSharedCheck_127_; 
v_snd_39_ = lean_ctor_get(v_b_38_, 1);
lean_inc(v_snd_39_);
v_head_40_ = lean_ctor_get(v_as_x27_37_, 0);
v_snd_41_ = lean_ctor_get(v_head_40_, 1);
v_tail_42_ = lean_ctor_get(v_as_x27_37_, 1);
v_fst_43_ = lean_ctor_get(v_b_38_, 0);
v_isSharedCheck_127_ = !lean_is_exclusive(v_b_38_);
if (v_isSharedCheck_127_ == 0)
{
lean_object* v_unused_128_; 
v_unused_128_ = lean_ctor_get(v_b_38_, 1);
lean_dec(v_unused_128_);
v___x_45_ = v_b_38_;
v_isShared_46_ = v_isSharedCheck_127_;
goto v_resetjp_44_;
}
else
{
lean_inc(v_fst_43_);
lean_dec(v_b_38_);
v___x_45_ = lean_box(0);
v_isShared_46_ = v_isSharedCheck_127_;
goto v_resetjp_44_;
}
v_resetjp_44_:
{
lean_object* v_fst_47_; lean_object* v_snd_48_; lean_object* v___x_50_; uint8_t v_isShared_51_; uint8_t v_isSharedCheck_126_; 
v_fst_47_ = lean_ctor_get(v_snd_39_, 0);
v_snd_48_ = lean_ctor_get(v_snd_39_, 1);
v_isSharedCheck_126_ = !lean_is_exclusive(v_snd_39_);
if (v_isSharedCheck_126_ == 0)
{
v___x_50_ = v_snd_39_;
v_isShared_51_ = v_isSharedCheck_126_;
goto v_resetjp_49_;
}
else
{
lean_inc(v_snd_48_);
lean_inc(v_fst_47_);
lean_dec(v_snd_39_);
v___x_50_ = lean_box(0);
v_isShared_51_ = v_isSharedCheck_126_;
goto v_resetjp_49_;
}
v_resetjp_49_:
{
lean_object* v_fst_52_; lean_object* v_fst_53_; lean_object* v_snd_54_; lean_object* v___x_55_; lean_object* v___x_56_; lean_object* v___x_57_; lean_object* v___x_58_; uint8_t v___x_59_; uint8_t v___x_60_; lean_object* v___x_61_; 
v_fst_52_ = lean_ctor_get(v_head_40_, 0);
v_fst_53_ = lean_ctor_get(v_snd_41_, 0);
v_snd_54_ = lean_ctor_get(v_snd_41_, 1);
v___x_55_ = lean_obj_once(&l_List_forIn_x27_loop___at___00bestAt_spec__0___redArg___closed__0, &l_List_forIn_x27_loop___at___00bestAt_spec__0___redArg___closed__0_once, _init_l_List_forIn_x27_loop___at___00bestAt_spec__0___redArg___closed__0);
lean_inc(v_nref_31_);
v___x_56_ = lp_mathlib_Nat_cast___at___00Mathlib_Tactic_Linarith_SimplexAlgorithm_postprocess_spec__0(v_nref_31_);
v___x_57_ = l_Rat_div(v___x_55_, v___x_56_);
lean_inc_ref(v_thr_34_);
lean_inc(v_M_x27_33_);
lean_inc_ref(v___x_57_);
lean_inc_ref(v_K_32_);
v___x_58_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_58_, 0, v_K_32_);
lean_ctor_set(v___x_58_, 1, v___x_57_);
lean_ctor_set(v___x_58_, 2, v_M_x27_33_);
lean_ctor_set(v___x_58_, 3, v_thr_34_);
v___x_59_ = lean_unbox(v_fst_52_);
v___x_60_ = lean_unbox(v_snd_54_);
lean_inc(v_fst_53_);
lean_inc_ref(v_box_35_);
v___x_61_ = lp_erdos883_Erdos883_Asym_Box_buildExplicit(v___x_58_, v_box_35_, v___x_59_, v_fst_53_, v___x_60_);
if (lean_obj_tag(v___x_61_) == 0)
{
lean_object* v___x_63_; 
lean_dec_ref(v___x_57_);
if (v_isShared_51_ == 0)
{
v___x_63_ = v___x_50_;
goto v_reusejp_62_;
}
else
{
lean_object* v_reuseFailAlloc_68_; 
v_reuseFailAlloc_68_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_68_, 0, v_fst_47_);
lean_ctor_set(v_reuseFailAlloc_68_, 1, v_snd_48_);
v___x_63_ = v_reuseFailAlloc_68_;
goto v_reusejp_62_;
}
v_reusejp_62_:
{
lean_object* v___x_65_; 
if (v_isShared_46_ == 0)
{
lean_ctor_set(v___x_45_, 1, v___x_63_);
v___x_65_ = v___x_45_;
goto v_reusejp_64_;
}
else
{
lean_object* v_reuseFailAlloc_67_; 
v_reuseFailAlloc_67_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_67_, 0, v_fst_43_);
lean_ctor_set(v_reuseFailAlloc_67_, 1, v___x_63_);
v___x_65_ = v_reuseFailAlloc_67_;
goto v_reusejp_64_;
}
v_reusejp_64_:
{
v_as_x27_37_ = v_tail_42_;
v_b_38_ = v___x_65_;
goto _start;
}
}
}
else
{
lean_object* v_val_69_; lean_object* v___x_71_; uint8_t v_isShared_72_; uint8_t v_isSharedCheck_125_; 
v_val_69_ = lean_ctor_get(v___x_61_, 0);
v_isSharedCheck_125_ = !lean_is_exclusive(v___x_61_);
if (v_isSharedCheck_125_ == 0)
{
v___x_71_ = v___x_61_;
v_isShared_72_ = v_isSharedCheck_125_;
goto v_resetjp_70_;
}
else
{
lean_inc(v_val_69_);
lean_dec(v___x_61_);
v___x_71_ = lean_box(0);
v_isShared_72_ = v_isSharedCheck_125_;
goto v_resetjp_70_;
}
v_resetjp_70_:
{
lean_object* v___x_73_; lean_object* v___x_74_; lean_object* v___x_75_; lean_object* v_np_77_; lean_object* v___x_122_; uint8_t v___x_123_; 
v___x_73_ = lean_unsigned_to_nat(1u);
v___x_74_ = lean_nat_add(v_fst_43_, v___x_73_);
lean_dec(v_fst_43_);
lean_inc_ref(v_e_36_);
lean_inc_ref(v_K_32_);
v___x_75_ = lp_erdos883_Erdos883_Asym_Box_slackPv(v_K_32_, v_val_69_, v___x_57_, v_e_36_);
v___x_122_ = lean_obj_once(&l_List_forIn_x27_loop___at___00bestAt_spec__0___redArg___closed__1, &l_List_forIn_x27_loop___at___00bestAt_spec__0___redArg___closed__1_once, _init_l_List_forIn_x27_loop___at___00bestAt_spec__0___redArg___closed__1);
lean_inc_ref(v___x_75_);
v___x_123_ = l_Rat_instDecidableLe(v___x_122_, v___x_75_);
if (v___x_123_ == 0)
{
v_np_77_ = v_fst_47_;
goto v___jp_76_;
}
else
{
lean_object* v___x_124_; 
v___x_124_ = lean_nat_add(v_fst_47_, v___x_73_);
lean_dec(v_fst_47_);
v_np_77_ = v___x_124_;
goto v___jp_76_;
}
v___jp_76_:
{
if (lean_obj_tag(v_snd_48_) == 0)
{
lean_object* v___x_79_; 
lean_inc(v_head_40_);
if (v_isShared_51_ == 0)
{
lean_ctor_set(v___x_50_, 1, v___x_75_);
lean_ctor_set(v___x_50_, 0, v_head_40_);
v___x_79_ = v___x_50_;
goto v_reusejp_78_;
}
else
{
lean_object* v_reuseFailAlloc_88_; 
v_reuseFailAlloc_88_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_88_, 0, v_head_40_);
lean_ctor_set(v_reuseFailAlloc_88_, 1, v___x_75_);
v___x_79_ = v_reuseFailAlloc_88_;
goto v_reusejp_78_;
}
v_reusejp_78_:
{
lean_object* v___x_81_; 
if (v_isShared_72_ == 0)
{
lean_ctor_set(v___x_71_, 0, v___x_79_);
v___x_81_ = v___x_71_;
goto v_reusejp_80_;
}
else
{
lean_object* v_reuseFailAlloc_87_; 
v_reuseFailAlloc_87_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_87_, 0, v___x_79_);
v___x_81_ = v_reuseFailAlloc_87_;
goto v_reusejp_80_;
}
v_reusejp_80_:
{
lean_object* v___x_83_; 
if (v_isShared_46_ == 0)
{
lean_ctor_set(v___x_45_, 1, v___x_81_);
lean_ctor_set(v___x_45_, 0, v_np_77_);
v___x_83_ = v___x_45_;
goto v_reusejp_82_;
}
else
{
lean_object* v_reuseFailAlloc_86_; 
v_reuseFailAlloc_86_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_86_, 0, v_np_77_);
lean_ctor_set(v_reuseFailAlloc_86_, 1, v___x_81_);
v___x_83_ = v_reuseFailAlloc_86_;
goto v_reusejp_82_;
}
v_reusejp_82_:
{
lean_object* v___x_84_; 
v___x_84_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_84_, 0, v___x_74_);
lean_ctor_set(v___x_84_, 1, v___x_83_);
v_as_x27_37_ = v_tail_42_;
v_b_38_ = v___x_84_;
goto _start;
}
}
}
}
else
{
lean_object* v_val_89_; lean_object* v_snd_90_; lean_object* v___x_92_; uint8_t v_isShared_93_; uint8_t v_isSharedCheck_120_; 
lean_del_object(v___x_71_);
v_val_89_ = lean_ctor_get(v_snd_48_, 0);
lean_inc(v_val_89_);
v_snd_90_ = lean_ctor_get(v_val_89_, 1);
v_isSharedCheck_120_ = !lean_is_exclusive(v_val_89_);
if (v_isSharedCheck_120_ == 0)
{
lean_object* v_unused_121_; 
v_unused_121_ = lean_ctor_get(v_val_89_, 0);
lean_dec(v_unused_121_);
v___x_92_ = v_val_89_;
v_isShared_93_ = v_isSharedCheck_120_;
goto v_resetjp_91_;
}
else
{
lean_inc(v_snd_90_);
lean_dec(v_val_89_);
v___x_92_ = lean_box(0);
v_isShared_93_ = v_isSharedCheck_120_;
goto v_resetjp_91_;
}
v_resetjp_91_:
{
uint8_t v___x_94_; 
lean_inc_ref(v___x_75_);
v___x_94_ = l_Rat_blt(v_snd_90_, v___x_75_);
if (v___x_94_ == 0)
{
lean_object* v___x_96_; 
lean_dec_ref(v___x_75_);
lean_del_object(v___x_45_);
if (v_isShared_93_ == 0)
{
lean_ctor_set(v___x_92_, 1, v_snd_48_);
lean_ctor_set(v___x_92_, 0, v_np_77_);
v___x_96_ = v___x_92_;
goto v_reusejp_95_;
}
else
{
lean_object* v_reuseFailAlloc_101_; 
v_reuseFailAlloc_101_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_101_, 0, v_np_77_);
lean_ctor_set(v_reuseFailAlloc_101_, 1, v_snd_48_);
v___x_96_ = v_reuseFailAlloc_101_;
goto v_reusejp_95_;
}
v_reusejp_95_:
{
lean_object* v___x_98_; 
if (v_isShared_51_ == 0)
{
lean_ctor_set(v___x_50_, 1, v___x_96_);
lean_ctor_set(v___x_50_, 0, v___x_74_);
v___x_98_ = v___x_50_;
goto v_reusejp_97_;
}
else
{
lean_object* v_reuseFailAlloc_100_; 
v_reuseFailAlloc_100_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_100_, 0, v___x_74_);
lean_ctor_set(v_reuseFailAlloc_100_, 1, v___x_96_);
v___x_98_ = v_reuseFailAlloc_100_;
goto v_reusejp_97_;
}
v_reusejp_97_:
{
v_as_x27_37_ = v_tail_42_;
v_b_38_ = v___x_98_;
goto _start;
}
}
}
else
{
lean_object* v___x_103_; uint8_t v_isShared_104_; uint8_t v_isSharedCheck_118_; 
v_isSharedCheck_118_ = !lean_is_exclusive(v_snd_48_);
if (v_isSharedCheck_118_ == 0)
{
lean_object* v_unused_119_; 
v_unused_119_ = lean_ctor_get(v_snd_48_, 0);
lean_dec(v_unused_119_);
v___x_103_ = v_snd_48_;
v_isShared_104_ = v_isSharedCheck_118_;
goto v_resetjp_102_;
}
else
{
lean_dec(v_snd_48_);
v___x_103_ = lean_box(0);
v_isShared_104_ = v_isSharedCheck_118_;
goto v_resetjp_102_;
}
v_resetjp_102_:
{
lean_object* v___x_106_; 
lean_inc(v_head_40_);
if (v_isShared_93_ == 0)
{
lean_ctor_set(v___x_92_, 1, v___x_75_);
lean_ctor_set(v___x_92_, 0, v_head_40_);
v___x_106_ = v___x_92_;
goto v_reusejp_105_;
}
else
{
lean_object* v_reuseFailAlloc_117_; 
v_reuseFailAlloc_117_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_117_, 0, v_head_40_);
lean_ctor_set(v_reuseFailAlloc_117_, 1, v___x_75_);
v___x_106_ = v_reuseFailAlloc_117_;
goto v_reusejp_105_;
}
v_reusejp_105_:
{
lean_object* v___x_108_; 
if (v_isShared_104_ == 0)
{
lean_ctor_set(v___x_103_, 0, v___x_106_);
v___x_108_ = v___x_103_;
goto v_reusejp_107_;
}
else
{
lean_object* v_reuseFailAlloc_116_; 
v_reuseFailAlloc_116_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_116_, 0, v___x_106_);
v___x_108_ = v_reuseFailAlloc_116_;
goto v_reusejp_107_;
}
v_reusejp_107_:
{
lean_object* v___x_110_; 
if (v_isShared_51_ == 0)
{
lean_ctor_set(v___x_50_, 1, v___x_108_);
lean_ctor_set(v___x_50_, 0, v_np_77_);
v___x_110_ = v___x_50_;
goto v_reusejp_109_;
}
else
{
lean_object* v_reuseFailAlloc_115_; 
v_reuseFailAlloc_115_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_115_, 0, v_np_77_);
lean_ctor_set(v_reuseFailAlloc_115_, 1, v___x_108_);
v___x_110_ = v_reuseFailAlloc_115_;
goto v_reusejp_109_;
}
v_reusejp_109_:
{
lean_object* v___x_112_; 
if (v_isShared_46_ == 0)
{
lean_ctor_set(v___x_45_, 1, v___x_110_);
lean_ctor_set(v___x_45_, 0, v___x_74_);
v___x_112_ = v___x_45_;
goto v_reusejp_111_;
}
else
{
lean_object* v_reuseFailAlloc_114_; 
v_reuseFailAlloc_114_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_114_, 0, v___x_74_);
lean_ctor_set(v_reuseFailAlloc_114_, 1, v___x_110_);
v___x_112_ = v_reuseFailAlloc_114_;
goto v_reusejp_111_;
}
v_reusejp_111_:
{
v_as_x27_37_ = v_tail_42_;
v_b_38_ = v___x_112_;
goto _start;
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
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00bestAt_spec__0___redArg___boxed(lean_object* v_nref_129_, lean_object* v_K_130_, lean_object* v_M_x27_131_, lean_object* v_thr_132_, lean_object* v_box_133_, lean_object* v_e_134_, lean_object* v_as_x27_135_, lean_object* v_b_136_){
_start:
{
lean_object* v_res_137_; 
v_res_137_ = l_List_forIn_x27_loop___at___00bestAt_spec__0___redArg(v_nref_129_, v_K_130_, v_M_x27_131_, v_thr_132_, v_box_133_, v_e_134_, v_as_x27_135_, v_b_136_);
lean_dec(v_as_x27_135_);
return v_res_137_;
}
}
LEAN_EXPORT lean_object* l_bestAt(lean_object* v_K_144_, lean_object* v_nref_145_, lean_object* v_e_146_, lean_object* v_thr_147_, lean_object* v_M_x27_148_, lean_object* v_box_149_){
_start:
{
lean_object* v___x_150_; lean_object* v___x_151_; lean_object* v___x_152_; lean_object* v_snd_153_; lean_object* v_fst_154_; lean_object* v___x_156_; uint8_t v_isShared_157_; uint8_t v_isSharedCheck_170_; 
v___x_150_ = lp_erdos883_Erdos883_Asym_Box_options;
v___x_151_ = ((lean_object*)(l_bestAt___closed__1));
v___x_152_ = l_List_forIn_x27_loop___at___00bestAt_spec__0___redArg(v_nref_145_, v_K_144_, v_M_x27_148_, v_thr_147_, v_box_149_, v_e_146_, v___x_150_, v___x_151_);
v_snd_153_ = lean_ctor_get(v___x_152_, 1);
v_fst_154_ = lean_ctor_get(v___x_152_, 0);
v_isSharedCheck_170_ = !lean_is_exclusive(v___x_152_);
if (v_isSharedCheck_170_ == 0)
{
v___x_156_ = v___x_152_;
v_isShared_157_ = v_isSharedCheck_170_;
goto v_resetjp_155_;
}
else
{
lean_inc(v_snd_153_);
lean_inc(v_fst_154_);
lean_dec(v___x_152_);
v___x_156_ = lean_box(0);
v_isShared_157_ = v_isSharedCheck_170_;
goto v_resetjp_155_;
}
v_resetjp_155_:
{
lean_object* v_fst_158_; lean_object* v_snd_159_; lean_object* v___x_161_; uint8_t v_isShared_162_; uint8_t v_isSharedCheck_169_; 
v_fst_158_ = lean_ctor_get(v_snd_153_, 0);
v_snd_159_ = lean_ctor_get(v_snd_153_, 1);
v_isSharedCheck_169_ = !lean_is_exclusive(v_snd_153_);
if (v_isSharedCheck_169_ == 0)
{
v___x_161_ = v_snd_153_;
v_isShared_162_ = v_isSharedCheck_169_;
goto v_resetjp_160_;
}
else
{
lean_inc(v_snd_159_);
lean_inc(v_fst_158_);
lean_dec(v_snd_153_);
v___x_161_ = lean_box(0);
v_isShared_162_ = v_isSharedCheck_169_;
goto v_resetjp_160_;
}
v_resetjp_160_:
{
lean_object* v___x_164_; 
if (v_isShared_162_ == 0)
{
v___x_164_ = v___x_161_;
goto v_reusejp_163_;
}
else
{
lean_object* v_reuseFailAlloc_168_; 
v_reuseFailAlloc_168_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_168_, 0, v_fst_158_);
lean_ctor_set(v_reuseFailAlloc_168_, 1, v_snd_159_);
v___x_164_ = v_reuseFailAlloc_168_;
goto v_reusejp_163_;
}
v_reusejp_163_:
{
lean_object* v___x_166_; 
if (v_isShared_157_ == 0)
{
lean_ctor_set(v___x_156_, 1, v___x_164_);
v___x_166_ = v___x_156_;
goto v_reusejp_165_;
}
else
{
lean_object* v_reuseFailAlloc_167_; 
v_reuseFailAlloc_167_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_167_, 0, v_fst_154_);
lean_ctor_set(v_reuseFailAlloc_167_, 1, v___x_164_);
v___x_166_ = v_reuseFailAlloc_167_;
goto v_reusejp_165_;
}
v_reusejp_165_:
{
return v___x_166_;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00bestAt_spec__0(lean_object* v_nref_171_, lean_object* v_K_172_, lean_object* v_M_x27_173_, lean_object* v_thr_174_, lean_object* v_box_175_, lean_object* v_e_176_, lean_object* v_as_177_, lean_object* v_as_x27_178_, lean_object* v_b_179_, lean_object* v_a_180_){
_start:
{
lean_object* v___x_181_; 
v___x_181_ = l_List_forIn_x27_loop___at___00bestAt_spec__0___redArg(v_nref_171_, v_K_172_, v_M_x27_173_, v_thr_174_, v_box_175_, v_e_176_, v_as_x27_178_, v_b_179_);
return v___x_181_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00bestAt_spec__0___boxed(lean_object* v_nref_182_, lean_object* v_K_183_, lean_object* v_M_x27_184_, lean_object* v_thr_185_, lean_object* v_box_186_, lean_object* v_e_187_, lean_object* v_as_188_, lean_object* v_as_x27_189_, lean_object* v_b_190_, lean_object* v_a_191_){
_start:
{
lean_object* v_res_192_; 
v_res_192_ = l_List_forIn_x27_loop___at___00bestAt_spec__0(v_nref_182_, v_K_183_, v_M_x27_184_, v_thr_185_, v_box_186_, v_e_187_, v_as_188_, v_as_x27_189_, v_b_190_, v_a_191_);
lean_dec(v_as_x27_189_);
lean_dec(v_as_188_);
return v_res_192_;
}
}
LEAN_EXPORT lean_object* l_fmtBest(lean_object* v_nref_195_, lean_object* v_x_196_){
_start:
{
if (lean_obj_tag(v_x_196_) == 0)
{
lean_object* v___x_197_; 
lean_dec(v_nref_195_);
v___x_197_ = ((lean_object*)(l_fmtBest___closed__0));
return v___x_197_;
}
else
{
lean_object* v_val_198_; lean_object* v_fst_199_; lean_object* v_snd_200_; lean_object* v_snd_201_; lean_object* v_fst_202_; lean_object* v_fst_203_; lean_object* v_snd_204_; lean_object* v___x_205_; lean_object* v___x_206_; lean_object* v___x_207_; lean_object* v_g_208_; uint8_t v___x_209_; lean_object* v___x_210_; lean_object* v___x_211_; lean_object* v___x_212_; lean_object* v___x_213_; lean_object* v___x_214_; lean_object* v___x_215_; lean_object* v___y_217_; uint8_t v___x_227_; 
v_val_198_ = lean_ctor_get(v_x_196_, 0);
lean_inc(v_val_198_);
lean_dec_ref_known(v_x_196_, 1);
v_fst_199_ = lean_ctor_get(v_val_198_, 0);
lean_inc(v_fst_199_);
v_snd_200_ = lean_ctor_get(v_fst_199_, 1);
lean_inc(v_snd_200_);
v_snd_201_ = lean_ctor_get(v_val_198_, 1);
lean_inc(v_snd_201_);
lean_dec(v_val_198_);
v_fst_202_ = lean_ctor_get(v_fst_199_, 0);
lean_inc(v_fst_202_);
lean_dec(v_fst_199_);
v_fst_203_ = lean_ctor_get(v_snd_200_, 0);
lean_inc(v_fst_203_);
v_snd_204_ = lean_ctor_get(v_snd_200_, 1);
lean_inc(v_snd_204_);
lean_dec(v_snd_200_);
v___x_205_ = lp_mathlib_Nat_cast___at___00Mathlib_Tactic_Linarith_SimplexAlgorithm_postprocess_spec__0(v_nref_195_);
v___x_206_ = l_Rat_mul(v_snd_201_, v___x_205_);
lean_dec(v_snd_201_);
v___x_207_ = lean_obj_once(&l_List_forIn_x27_loop___at___00bestAt_spec__0___redArg___closed__0, &l_List_forIn_x27_loop___at___00bestAt_spec__0___redArg___closed__0_once, _init_l_List_forIn_x27_loop___at___00bestAt_spec__0___redArg___closed__0);
v_g_208_ = l_Rat_div(v___x_206_, v___x_207_);
lean_dec_ref(v___x_206_);
v___x_209_ = lean_unbox(v_fst_202_);
lean_dec(v_fst_202_);
v___x_210_ = l_kindStr(v___x_209_);
v___x_211_ = ((lean_object*)(l_fmtBest___closed__1));
v___x_212_ = lean_string_append(v___x_210_, v___x_211_);
v___x_213_ = l_Nat_reprFast(v_fst_203_);
v___x_214_ = lean_string_append(v___x_212_, v___x_213_);
lean_dec_ref(v___x_213_);
v___x_215_ = lean_string_append(v___x_214_, v___x_211_);
v___x_227_ = lean_unbox(v_snd_204_);
lean_dec(v_snd_204_);
if (v___x_227_ == 0)
{
lean_object* v___x_228_; 
v___x_228_ = lean_unsigned_to_nat(0u);
v___y_217_ = v___x_228_;
goto v___jp_216_;
}
else
{
lean_object* v___x_229_; 
v___x_229_ = lean_unsigned_to_nat(1u);
v___y_217_ = v___x_229_;
goto v___jp_216_;
}
v___jp_216_:
{
lean_object* v___x_218_; lean_object* v___x_219_; lean_object* v___x_220_; double v___x_221_; lean_object* v___x_222_; lean_object* v___x_223_; lean_object* v___x_224_; lean_object* v___x_225_; lean_object* v___x_226_; 
v___x_218_ = l_Nat_reprFast(v___y_217_);
v___x_219_ = lean_string_append(v___x_215_, v___x_218_);
lean_dec_ref(v___x_218_);
v___x_220_ = lean_string_append(v___x_219_, v___x_211_);
lean_inc_ref(v_g_208_);
v___x_221_ = l_ratFloat(v_g_208_);
v___x_222_ = lean_float_to_string(v___x_221_);
v___x_223_ = lean_string_append(v___x_220_, v___x_222_);
lean_dec_ref(v___x_222_);
v___x_224_ = lean_string_append(v___x_223_, v___x_211_);
v___x_225_ = l_ratStr(v_g_208_);
v___x_226_ = lean_string_append(v___x_224_, v___x_225_);
lean_dec_ref(v___x_225_);
return v___x_226_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00litL_spec__0(lean_object* v_a_233_, lean_object* v_a_234_){
_start:
{
if (lean_obj_tag(v_a_233_) == 0)
{
lean_object* v___x_235_; 
v___x_235_ = l_List_reverse___redArg(v_a_234_);
return v___x_235_;
}
else
{
lean_object* v_head_236_; lean_object* v_tail_237_; lean_object* v___x_239_; uint8_t v_isShared_240_; uint8_t v_isSharedCheck_256_; 
v_head_236_ = lean_ctor_get(v_a_233_, 0);
v_tail_237_ = lean_ctor_get(v_a_233_, 1);
v_isSharedCheck_256_ = !lean_is_exclusive(v_a_233_);
if (v_isSharedCheck_256_ == 0)
{
v___x_239_ = v_a_233_;
v_isShared_240_ = v_isSharedCheck_256_;
goto v_resetjp_238_;
}
else
{
lean_inc(v_tail_237_);
lean_inc(v_head_236_);
lean_dec(v_a_233_);
v___x_239_ = lean_box(0);
v_isShared_240_ = v_isSharedCheck_256_;
goto v_resetjp_238_;
}
v_resetjp_238_:
{
lean_object* v_fst_241_; lean_object* v_snd_242_; lean_object* v___x_243_; lean_object* v___x_244_; lean_object* v___x_245_; lean_object* v___x_246_; lean_object* v___x_247_; lean_object* v___x_248_; lean_object* v___x_249_; lean_object* v___x_250_; lean_object* v___x_251_; lean_object* v___x_253_; 
v_fst_241_ = lean_ctor_get(v_head_236_, 0);
lean_inc(v_fst_241_);
v_snd_242_ = lean_ctor_get(v_head_236_, 1);
lean_inc(v_snd_242_);
lean_dec(v_head_236_);
v___x_243_ = ((lean_object*)(l_List_mapTR_loop___at___00litL_spec__0___closed__0));
v___x_244_ = ((lean_object*)(l_List_mapTR_loop___at___00litL_spec__0___closed__1));
v___x_245_ = l_ratStr(v_fst_241_);
v___x_246_ = lean_string_append(v___x_244_, v___x_245_);
lean_dec_ref(v___x_245_);
v___x_247_ = lean_string_append(v___x_246_, v___x_243_);
v___x_248_ = l_ratStr(v_snd_242_);
v___x_249_ = lean_string_append(v___x_247_, v___x_248_);
lean_dec_ref(v___x_248_);
v___x_250_ = ((lean_object*)(l_List_mapTR_loop___at___00litL_spec__0___closed__2));
v___x_251_ = lean_string_append(v___x_249_, v___x_250_);
if (v_isShared_240_ == 0)
{
lean_ctor_set(v___x_239_, 1, v_a_234_);
lean_ctor_set(v___x_239_, 0, v___x_251_);
v___x_253_ = v___x_239_;
goto v_reusejp_252_;
}
else
{
lean_object* v_reuseFailAlloc_255_; 
v_reuseFailAlloc_255_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_255_, 0, v___x_251_);
lean_ctor_set(v_reuseFailAlloc_255_, 1, v_a_234_);
v___x_253_ = v_reuseFailAlloc_255_;
goto v_reusejp_252_;
}
v_reusejp_252_:
{
v_a_233_ = v_tail_237_;
v_a_234_ = v___x_253_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l_litL(lean_object* v_l_259_){
_start:
{
lean_object* v___x_260_; lean_object* v___x_261_; lean_object* v___x_262_; lean_object* v___x_263_; lean_object* v___x_264_; lean_object* v___x_265_; lean_object* v___x_266_; lean_object* v___x_267_; 
v___x_260_ = ((lean_object*)(l_litL___closed__0));
v___x_261_ = ((lean_object*)(l_List_mapTR_loop___at___00litL_spec__0___closed__0));
v___x_262_ = lean_box(0);
v___x_263_ = l_List_mapTR_loop___at___00litL_spec__0(v_l_259_, v___x_262_);
v___x_264_ = l_String_intercalate(v___x_261_, v___x_263_);
v___x_265_ = lean_string_append(v___x_260_, v___x_264_);
lean_dec_ref(v___x_264_);
v___x_266_ = ((lean_object*)(l_litL___closed__1));
v___x_267_ = lean_string_append(v___x_265_, v___x_266_);
return v___x_267_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__8___closed__0(void){
_start:
{
lean_object* v___x_268_; lean_object* v___x_269_; 
v___x_268_ = l_instInhabitedRat;
v___x_269_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_269_, 0, v___x_268_);
lean_ctor_set(v___x_269_, 1, v___x_268_);
return v___x_269_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__8___closed__2(void){
_start:
{
lean_object* v___x_271_; lean_object* v___x_272_; lean_object* v___x_273_; 
v___x_271_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__8___closed__0, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__8___closed__0_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__8___closed__0);
v___x_272_ = l_instInhabitedRat;
v___x_273_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_273_, 0, v___x_272_);
lean_ctor_set(v___x_273_, 1, v___x_271_);
return v___x_273_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__8___closed__3(void){
_start:
{
lean_object* v___x_274_; lean_object* v___x_275_; 
v___x_274_ = lp_erdos883_Erdos883_Asym_Box_boxes;
v___x_275_ = lean_array_mk(v___x_274_);
return v___x_275_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__8___closed__4(void){
_start:
{
lean_object* v___x_276_; lean_object* v___x_277_; 
v___x_276_ = lean_unsigned_to_nat(20u);
v___x_277_ = lp_mathlib_Nat_cast___at___00Mathlib_Tactic_Linarith_SimplexAlgorithm_postprocess_spec__0(v___x_276_);
return v___x_277_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__8(lean_object* v___x_297_, lean_object* v___x_298_, lean_object* v_pi_299_, lean_object* v_fst_300_, lean_object* v_fst_301_, lean_object* v_snd_302_, lean_object* v_fst_303_, lean_object* v_as_304_, size_t v_sz_305_, size_t v_i_306_, lean_object* v_b_307_){
_start:
{
lean_object* v_a_310_; uint8_t v___x_314_; 
v___x_314_ = lean_usize_dec_lt(v_i_306_, v_sz_305_);
if (v___x_314_ == 0)
{
lean_object* v___x_315_; 
lean_dec_ref(v_fst_303_);
lean_dec_ref(v_snd_302_);
lean_dec_ref(v_fst_301_);
lean_dec(v_fst_300_);
lean_dec(v_pi_299_);
v___x_315_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_315_, 0, v_b_307_);
return v___x_315_;
}
else
{
lean_object* v___x_316_; lean_object* v___x_321_; lean_object* v_nb_322_; lean_object* v_a_323_; lean_object* v___x_324_; lean_object* v___x_325_; lean_object* v___x_326_; lean_object* v___x_327_; lean_object* v___x_328_; lean_object* v___x_329_; lean_object* v___x_330_; lean_object* v___x_331_; uint8_t v___x_332_; 
v___x_316_ = lean_box(0);
v___x_321_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__8___closed__1));
v_nb_322_ = lean_unsigned_to_nat(0u);
v_a_323_ = lean_array_uget_borrowed(v_as_304_, v_i_306_);
v___x_324_ = ((lean_object*)(l_fmtBest___closed__1));
v___x_325_ = lean_box(0);
v___x_326_ = l_String_splitOnAux(v_a_323_, v___x_324_, v_nb_322_, v_nb_322_, v_nb_322_, v___x_325_);
v___x_327_ = lean_array_mk(v___x_326_);
v___x_328_ = lean_array_get_borrowed(v___x_321_, v___x_327_, v_nb_322_);
v___x_329_ = lean_string_utf8_byte_size(v___x_328_);
lean_inc(v___x_328_);
v___x_330_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_330_, 0, v___x_328_);
lean_ctor_set(v___x_330_, 1, v_nb_322_);
lean_ctor_set(v___x_330_, 2, v___x_329_);
v___x_331_ = l_String_Slice_toNat_x21(v___x_330_);
lean_dec_ref_known(v___x_330_, 3);
v___x_332_ = lean_nat_dec_le(v___x_297_, v___x_331_);
if (v___x_332_ == 0)
{
lean_dec(v___x_331_);
lean_dec_ref(v___x_327_);
v_a_310_ = v___x_316_;
goto v___jp_309_;
}
else
{
uint8_t v___x_333_; 
v___x_333_ = lean_nat_dec_lt(v___x_331_, v___x_298_);
if (v___x_333_ == 0)
{
lean_dec(v___x_331_);
lean_dec_ref(v___x_327_);
v_a_310_ = v___x_316_;
goto v___jp_309_;
}
else
{
lean_object* v___x_334_; lean_object* v___x_335_; lean_object* v___x_336_; lean_object* v_snd_337_; lean_object* v_fst_338_; lean_object* v_fst_339_; lean_object* v_snd_340_; lean_object* v___x_341_; lean_object* v___x_342_; lean_object* v_num_343_; lean_object* v___x_345_; uint8_t v_isShared_346_; uint8_t v_isSharedCheck_477_; 
v___x_334_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__8___closed__2, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__8___closed__2_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__8___closed__2);
v___x_335_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__8___closed__3, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__8___closed__3_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__8___closed__3);
v___x_336_ = lean_array_get_borrowed(v___x_334_, v___x_335_, v___x_331_);
v_snd_337_ = lean_ctor_get(v___x_336_, 1);
v_fst_338_ = lean_ctor_get(v___x_336_, 0);
v_fst_339_ = lean_ctor_get(v_snd_337_, 0);
v_snd_340_ = lean_ctor_get(v_snd_337_, 1);
v___x_341_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__8___closed__4, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__8___closed__4_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__8___closed__4);
v___x_342_ = l_Rat_mul(v_fst_338_, v___x_341_);
v_num_343_ = lean_ctor_get(v___x_342_, 0);
v_isSharedCheck_477_ = !lean_is_exclusive(v___x_342_);
if (v_isSharedCheck_477_ == 0)
{
lean_object* v_unused_478_; 
v_unused_478_ = lean_ctor_get(v___x_342_, 1);
lean_dec(v_unused_478_);
v___x_345_ = v___x_342_;
v_isShared_346_ = v_isSharedCheck_477_;
goto v_resetjp_344_;
}
else
{
lean_inc(v_num_343_);
lean_dec(v___x_342_);
v___x_345_ = lean_box(0);
v_isShared_346_ = v_isSharedCheck_477_;
goto v_resetjp_344_;
}
v_resetjp_344_:
{
lean_object* v___x_347_; lean_object* v_num_348_; lean_object* v___x_350_; uint8_t v_isShared_351_; uint8_t v_isSharedCheck_475_; 
v___x_347_ = l_Rat_mul(v_fst_339_, v___x_341_);
v_num_348_ = lean_ctor_get(v___x_347_, 0);
v_isSharedCheck_475_ = !lean_is_exclusive(v___x_347_);
if (v_isSharedCheck_475_ == 0)
{
lean_object* v_unused_476_; 
v_unused_476_ = lean_ctor_get(v___x_347_, 1);
lean_dec(v_unused_476_);
v___x_350_ = v___x_347_;
v_isShared_351_ = v_isSharedCheck_475_;
goto v_resetjp_349_;
}
else
{
lean_inc(v_num_348_);
lean_dec(v___x_347_);
v___x_350_ = lean_box(0);
v_isShared_351_ = v_isSharedCheck_475_;
goto v_resetjp_349_;
}
v_resetjp_349_:
{
lean_object* v___x_352_; lean_object* v_num_353_; lean_object* v___x_355_; uint8_t v_isShared_356_; uint8_t v_isSharedCheck_473_; 
v___x_352_ = l_Rat_mul(v_snd_340_, v___x_341_);
v_num_353_ = lean_ctor_get(v___x_352_, 0);
v_isSharedCheck_473_ = !lean_is_exclusive(v___x_352_);
if (v_isSharedCheck_473_ == 0)
{
lean_object* v_unused_474_; 
v_unused_474_ = lean_ctor_get(v___x_352_, 1);
lean_dec(v_unused_474_);
v___x_355_ = v___x_352_;
v_isShared_356_ = v_isSharedCheck_473_;
goto v_resetjp_354_;
}
else
{
lean_inc(v_num_353_);
lean_dec(v___x_352_);
v___x_355_ = lean_box(0);
v_isShared_356_ = v_isSharedCheck_473_;
goto v_resetjp_354_;
}
v_resetjp_354_:
{
lean_object* v___x_357_; lean_object* v___x_358_; lean_object* v___x_359_; lean_object* v___x_360_; lean_object* v___x_361_; lean_object* v___x_362_; lean_object* v___x_363_; lean_object* v___x_364_; lean_object* v___x_365_; lean_object* v___x_366_; lean_object* v___x_367_; lean_object* v___x_368_; lean_object* v___x_369_; uint8_t v___x_370_; 
lean_inc(v_pi_299_);
v___x_357_ = l_Nat_reprFast(v_pi_299_);
v___x_358_ = lean_string_append(v___x_357_, v___x_324_);
v___x_359_ = l_Nat_reprFast(v___x_331_);
v___x_360_ = lean_string_append(v___x_358_, v___x_359_);
lean_dec_ref(v___x_359_);
v___x_361_ = lean_string_append(v___x_360_, v___x_324_);
v___x_362_ = l_Int_repr(v_num_343_);
lean_dec(v_num_343_);
v___x_363_ = lean_string_append(v___x_361_, v___x_362_);
lean_dec_ref(v___x_362_);
v___x_364_ = lean_string_append(v___x_363_, v___x_324_);
v___x_365_ = l_Int_repr(v_num_348_);
lean_dec(v_num_348_);
v___x_366_ = lean_string_append(v___x_364_, v___x_365_);
lean_dec_ref(v___x_365_);
v___x_367_ = lean_string_append(v___x_366_, v___x_324_);
v___x_368_ = l_Int_repr(v_num_353_);
lean_dec(v_num_353_);
v___x_369_ = lean_string_append(v___x_367_, v___x_368_);
lean_dec_ref(v___x_368_);
lean_inc(v___x_336_);
v___x_370_ = lp_erdos883_Erdos883_Asym_Box_isStrip(v___x_336_);
if (v___x_370_ == 0)
{
lean_object* v___x_371_; lean_object* v___x_372_; lean_object* v___x_373_; lean_object* v___x_374_; lean_object* v___x_375_; lean_object* v___x_376_; lean_object* v___x_377_; lean_object* v___x_378_; uint8_t v___y_391_; lean_object* v___x_462_; lean_object* v___x_463_; uint8_t v___x_464_; 
v___x_371_ = lean_unsigned_to_nat(1u);
v___x_372_ = lean_unsigned_to_nat(3u);
v___x_373_ = lean_unsigned_to_nat(4u);
v___x_374_ = lean_unsigned_to_nat(2u);
v___x_375_ = lean_array_get_borrowed(v___x_321_, v___x_327_, v___x_371_);
v___x_376_ = lean_string_utf8_byte_size(v___x_375_);
lean_inc(v___x_375_);
v___x_377_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_377_, 0, v___x_375_);
lean_ctor_set(v___x_377_, 1, v_nb_322_);
lean_ctor_set(v___x_377_, 2, v___x_376_);
v___x_378_ = l_String_Slice_toNat_x21(v___x_377_);
lean_dec_ref_known(v___x_377_, 3);
v___x_462_ = lean_array_get_borrowed(v___x_321_, v___x_327_, v___x_374_);
v___x_463_ = ((lean_object*)(l_kindStr___closed__0));
v___x_464_ = lean_string_dec_eq(v___x_462_, v___x_463_);
if (v___x_464_ == 0)
{
uint8_t v___x_465_; 
v___x_465_ = 1;
v___y_391_ = v___x_465_;
goto v___jp_390_;
}
else
{
uint8_t v___x_466_; 
v___x_466_ = 0;
v___y_391_ = v___x_466_;
goto v___jp_390_;
}
v___jp_379_:
{
lean_object* v___x_380_; lean_object* v___x_381_; lean_object* v___x_382_; lean_object* v___x_383_; lean_object* v___x_384_; lean_object* v___x_385_; lean_object* v___x_386_; lean_object* v___x_387_; lean_object* v___x_388_; lean_object* v___x_389_; 
v___x_380_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__8___closed__5));
v___x_381_ = lean_string_append(v___x_369_, v___x_380_);
v___x_382_ = l_Nat_reprFast(v___x_378_);
v___x_383_ = lean_string_append(v___x_381_, v___x_382_);
lean_dec_ref(v___x_382_);
v___x_384_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__8___closed__6));
v___x_385_ = lean_string_append(v___x_383_, v___x_384_);
v___x_386_ = lean_unsigned_to_nat(5u);
v___x_387_ = lean_array_get(v___x_321_, v___x_327_, v___x_386_);
lean_dec_ref(v___x_327_);
v___x_388_ = lean_string_append(v___x_385_, v___x_387_);
lean_dec(v___x_387_);
v___x_389_ = lp_batteries_IO_println___at___00Batteries_Tactic_Lint_lintCore_spec__3(v___x_388_);
if (lean_obj_tag(v___x_389_) == 0)
{
lean_dec_ref_known(v___x_389_, 1);
goto v___jp_317_;
}
else
{
lean_dec_ref(v_fst_303_);
lean_dec_ref(v_snd_302_);
lean_dec_ref(v_fst_301_);
lean_dec(v_fst_300_);
lean_dec(v_pi_299_);
return v___x_389_;
}
}
v___jp_390_:
{
lean_object* v___x_392_; uint8_t v___x_393_; 
v___x_392_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__8___closed__10));
v___x_393_ = l_List_elem___at___00__private_Lean_Meta_Tactic_Grind_EMatchTheorem_0__Lean_Meta_Grind_ppParamsAt_spec__0(v___x_378_, v___x_392_);
if (v___x_393_ == 0)
{
lean_del_object(v___x_355_);
lean_del_object(v___x_350_);
lean_del_object(v___x_345_);
goto v___jp_379_;
}
else
{
lean_object* v___x_394_; lean_object* v___x_395_; lean_object* v___x_396_; lean_object* v___x_397_; lean_object* v___x_398_; lean_object* v___x_399_; uint8_t v___x_400_; lean_object* v___x_401_; lean_object* v___x_403_; 
v___x_394_ = lean_array_get_borrowed(v___x_321_, v___x_327_, v___x_372_);
v___x_395_ = lean_string_utf8_byte_size(v___x_394_);
lean_inc(v___x_394_);
v___x_396_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_396_, 0, v___x_394_);
lean_ctor_set(v___x_396_, 1, v_nb_322_);
lean_ctor_set(v___x_396_, 2, v___x_395_);
v___x_397_ = l_String_Slice_toNat_x21(v___x_396_);
lean_dec_ref_known(v___x_396_, 3);
v___x_398_ = lean_array_get_borrowed(v___x_321_, v___x_327_, v___x_373_);
v___x_399_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__8___closed__11));
v___x_400_ = lean_string_dec_eq(v___x_398_, v___x_399_);
v___x_401_ = lean_box(v___x_400_);
lean_inc(v___x_397_);
if (v_isShared_356_ == 0)
{
lean_ctor_set(v___x_355_, 1, v___x_401_);
lean_ctor_set(v___x_355_, 0, v___x_397_);
v___x_403_ = v___x_355_;
goto v_reusejp_402_;
}
else
{
lean_object* v_reuseFailAlloc_461_; 
v_reuseFailAlloc_461_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_461_, 0, v___x_397_);
lean_ctor_set(v_reuseFailAlloc_461_, 1, v___x_401_);
v___x_403_ = v_reuseFailAlloc_461_;
goto v_reusejp_402_;
}
v_reusejp_402_:
{
lean_object* v___x_404_; lean_object* v___x_406_; 
v___x_404_ = lean_box(v___y_391_);
if (v_isShared_351_ == 0)
{
lean_ctor_set(v___x_350_, 1, v___x_403_);
lean_ctor_set(v___x_350_, 0, v___x_404_);
v___x_406_ = v___x_350_;
goto v_reusejp_405_;
}
else
{
lean_object* v_reuseFailAlloc_460_; 
v_reuseFailAlloc_460_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_460_, 0, v___x_404_);
lean_ctor_set(v_reuseFailAlloc_460_, 1, v___x_403_);
v___x_406_ = v_reuseFailAlloc_460_;
goto v_reusejp_405_;
}
v_reusejp_405_:
{
lean_object* v___x_407_; lean_object* v___x_408_; lean_object* v___x_409_; lean_object* v___x_410_; lean_object* v___x_411_; 
v___x_407_ = lean_obj_once(&l_List_forIn_x27_loop___at___00bestAt_spec__0___redArg___closed__0, &l_List_forIn_x27_loop___at___00bestAt_spec__0___redArg___closed__0_once, _init_l_List_forIn_x27_loop___at___00bestAt_spec__0___redArg___closed__0);
lean_inc(v_fst_300_);
v___x_408_ = lp_mathlib_Nat_cast___at___00Mathlib_Tactic_Linarith_SimplexAlgorithm_postprocess_spec__0(v_fst_300_);
v___x_409_ = l_Rat_div(v___x_407_, v___x_408_);
lean_inc_ref(v_snd_302_);
lean_inc(v___x_378_);
lean_inc_ref(v___x_409_);
lean_inc_ref(v_fst_301_);
v___x_410_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_410_, 0, v_fst_301_);
lean_ctor_set(v___x_410_, 1, v___x_409_);
lean_ctor_set(v___x_410_, 2, v___x_378_);
lean_ctor_set(v___x_410_, 3, v_snd_302_);
lean_inc(v___x_336_);
v___x_411_ = lp_erdos883_Erdos883_Asym_Box_buildExplicit(v___x_410_, v___x_336_, v___y_391_, v___x_397_, v___x_400_);
if (lean_obj_tag(v___x_411_) == 0)
{
lean_dec_ref(v___x_409_);
lean_dec_ref(v___x_406_);
lean_del_object(v___x_345_);
goto v___jp_379_;
}
else
{
lean_object* v_val_412_; lean_object* v___x_414_; uint8_t v_isShared_415_; uint8_t v_isSharedCheck_459_; 
v_val_412_ = lean_ctor_get(v___x_411_, 0);
v_isSharedCheck_459_ = !lean_is_exclusive(v___x_411_);
if (v_isSharedCheck_459_ == 0)
{
v___x_414_ = v___x_411_;
v_isShared_415_ = v_isSharedCheck_459_;
goto v_resetjp_413_;
}
else
{
lean_inc(v_val_412_);
lean_dec(v___x_411_);
v___x_414_ = lean_box(0);
v_isShared_415_ = v_isSharedCheck_459_;
goto v_resetjp_413_;
}
v_resetjp_413_:
{
lean_object* v___x_416_; lean_object* v___x_417_; uint8_t v___x_418_; 
lean_inc_ref(v_fst_303_);
lean_inc_ref(v_fst_301_);
v___x_416_ = lp_erdos883_Erdos883_Asym_Box_slackPv(v_fst_301_, v_val_412_, v___x_409_, v_fst_303_);
v___x_417_ = lean_obj_once(&l_List_forIn_x27_loop___at___00bestAt_spec__0___redArg___closed__1, &l_List_forIn_x27_loop___at___00bestAt_spec__0___redArg___closed__1_once, _init_l_List_forIn_x27_loop___at___00bestAt_spec__0___redArg___closed__1);
lean_inc_ref(v___x_416_);
v___x_418_ = l_Rat_instDecidableLe(v___x_417_, v___x_416_);
if (v___x_418_ == 0)
{
lean_object* v___x_419_; lean_object* v___x_420_; lean_object* v___x_421_; lean_object* v___x_422_; lean_object* v___x_423_; lean_object* v___x_424_; lean_object* v___x_426_; 
v___x_419_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__8___closed__12));
v___x_420_ = lean_string_append(v___x_369_, v___x_419_);
v___x_421_ = l_Nat_reprFast(v___x_378_);
v___x_422_ = lean_string_append(v___x_420_, v___x_421_);
lean_dec_ref(v___x_421_);
v___x_423_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__8___closed__13));
v___x_424_ = lean_string_append(v___x_422_, v___x_423_);
if (v_isShared_346_ == 0)
{
lean_ctor_set(v___x_345_, 1, v___x_416_);
lean_ctor_set(v___x_345_, 0, v___x_406_);
v___x_426_ = v___x_345_;
goto v_reusejp_425_;
}
else
{
lean_object* v_reuseFailAlloc_438_; 
v_reuseFailAlloc_438_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_438_, 0, v___x_406_);
lean_ctor_set(v_reuseFailAlloc_438_, 1, v___x_416_);
v___x_426_ = v_reuseFailAlloc_438_;
goto v_reusejp_425_;
}
v_reusejp_425_:
{
lean_object* v___x_428_; 
if (v_isShared_415_ == 0)
{
lean_ctor_set(v___x_414_, 0, v___x_426_);
v___x_428_ = v___x_414_;
goto v_reusejp_427_;
}
else
{
lean_object* v_reuseFailAlloc_437_; 
v_reuseFailAlloc_437_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_437_, 0, v___x_426_);
v___x_428_ = v_reuseFailAlloc_437_;
goto v_reusejp_427_;
}
v_reusejp_427_:
{
lean_object* v___x_429_; lean_object* v___x_430_; lean_object* v___x_431_; lean_object* v___x_432_; lean_object* v___x_433_; lean_object* v___x_434_; lean_object* v___x_435_; lean_object* v___x_436_; 
lean_inc(v_fst_300_);
v___x_429_ = l_fmtBest(v_fst_300_, v___x_428_);
v___x_430_ = lean_string_append(v___x_424_, v___x_429_);
lean_dec_ref(v___x_429_);
v___x_431_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__8___closed__6));
v___x_432_ = lean_string_append(v___x_430_, v___x_431_);
v___x_433_ = lean_unsigned_to_nat(5u);
v___x_434_ = lean_array_get(v___x_321_, v___x_327_, v___x_433_);
lean_dec_ref(v___x_327_);
v___x_435_ = lean_string_append(v___x_432_, v___x_434_);
lean_dec(v___x_434_);
v___x_436_ = lp_batteries_IO_println___at___00Batteries_Tactic_Lint_lintCore_spec__3(v___x_435_);
if (lean_obj_tag(v___x_436_) == 0)
{
lean_dec_ref_known(v___x_436_, 1);
goto v___jp_317_;
}
else
{
lean_dec_ref(v_fst_303_);
lean_dec_ref(v_snd_302_);
lean_dec_ref(v_fst_301_);
lean_dec(v_fst_300_);
lean_dec(v_pi_299_);
return v___x_436_;
}
}
}
}
else
{
lean_object* v___x_439_; lean_object* v___x_440_; lean_object* v___x_441_; lean_object* v___x_442_; lean_object* v___x_443_; lean_object* v___x_444_; lean_object* v___x_446_; 
v___x_439_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__8___closed__14));
v___x_440_ = lean_string_append(v___x_369_, v___x_439_);
v___x_441_ = l_Nat_reprFast(v___x_378_);
v___x_442_ = lean_string_append(v___x_440_, v___x_441_);
lean_dec_ref(v___x_441_);
v___x_443_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__8___closed__13));
v___x_444_ = lean_string_append(v___x_442_, v___x_443_);
if (v_isShared_346_ == 0)
{
lean_ctor_set(v___x_345_, 1, v___x_416_);
lean_ctor_set(v___x_345_, 0, v___x_406_);
v___x_446_ = v___x_345_;
goto v_reusejp_445_;
}
else
{
lean_object* v_reuseFailAlloc_458_; 
v_reuseFailAlloc_458_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_458_, 0, v___x_406_);
lean_ctor_set(v_reuseFailAlloc_458_, 1, v___x_416_);
v___x_446_ = v_reuseFailAlloc_458_;
goto v_reusejp_445_;
}
v_reusejp_445_:
{
lean_object* v___x_448_; 
if (v_isShared_415_ == 0)
{
lean_ctor_set(v___x_414_, 0, v___x_446_);
v___x_448_ = v___x_414_;
goto v_reusejp_447_;
}
else
{
lean_object* v_reuseFailAlloc_457_; 
v_reuseFailAlloc_457_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_457_, 0, v___x_446_);
v___x_448_ = v_reuseFailAlloc_457_;
goto v_reusejp_447_;
}
v_reusejp_447_:
{
lean_object* v___x_449_; lean_object* v___x_450_; lean_object* v___x_451_; lean_object* v___x_452_; lean_object* v___x_453_; lean_object* v___x_454_; lean_object* v___x_455_; lean_object* v___x_456_; 
lean_inc(v_fst_300_);
v___x_449_ = l_fmtBest(v_fst_300_, v___x_448_);
v___x_450_ = lean_string_append(v___x_444_, v___x_449_);
lean_dec_ref(v___x_449_);
v___x_451_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__8___closed__6));
v___x_452_ = lean_string_append(v___x_450_, v___x_451_);
v___x_453_ = lean_unsigned_to_nat(5u);
v___x_454_ = lean_array_get(v___x_321_, v___x_327_, v___x_453_);
lean_dec_ref(v___x_327_);
v___x_455_ = lean_string_append(v___x_452_, v___x_454_);
lean_dec(v___x_454_);
v___x_456_ = lp_batteries_IO_println___at___00Batteries_Tactic_Lint_lintCore_spec__3(v___x_455_);
if (lean_obj_tag(v___x_456_) == 0)
{
lean_dec_ref_known(v___x_456_, 1);
goto v___jp_317_;
}
else
{
lean_dec_ref(v_fst_303_);
lean_dec_ref(v_snd_302_);
lean_dec_ref(v_fst_301_);
lean_dec(v_fst_300_);
lean_dec(v_pi_299_);
return v___x_456_;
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
}
else
{
lean_object* v___x_467_; lean_object* v___x_468_; lean_object* v___x_469_; lean_object* v___x_470_; lean_object* v___x_471_; lean_object* v___x_472_; 
lean_del_object(v___x_355_);
lean_del_object(v___x_350_);
lean_del_object(v___x_345_);
v___x_467_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__8___closed__15));
v___x_468_ = lean_string_append(v___x_369_, v___x_467_);
v___x_469_ = lean_unsigned_to_nat(5u);
v___x_470_ = lean_array_get(v___x_321_, v___x_327_, v___x_469_);
lean_dec_ref(v___x_327_);
v___x_471_ = lean_string_append(v___x_468_, v___x_470_);
lean_dec(v___x_470_);
v___x_472_ = lp_batteries_IO_println___at___00Batteries_Tactic_Lint_lintCore_spec__3(v___x_471_);
if (lean_obj_tag(v___x_472_) == 0)
{
lean_dec_ref_known(v___x_472_, 1);
v_a_310_ = v___x_316_;
goto v___jp_309_;
}
else
{
lean_dec_ref(v_fst_303_);
lean_dec_ref(v_snd_302_);
lean_dec_ref(v_fst_301_);
lean_dec(v_fst_300_);
lean_dec(v_pi_299_);
return v___x_472_;
}
}
}
}
}
}
}
v___jp_317_:
{
lean_object* v___x_318_; lean_object* v_flush_319_; lean_object* v___x_320_; 
v___x_318_ = lean_get_stdout();
v_flush_319_ = lean_ctor_get(v___x_318_, 0);
lean_inc_ref(v_flush_319_);
lean_dec_ref(v___x_318_);
v___x_320_ = lean_apply_1(v_flush_319_, lean_box(0));
if (lean_obj_tag(v___x_320_) == 0)
{
lean_dec_ref_known(v___x_320_, 1);
v_a_310_ = v___x_316_;
goto v___jp_309_;
}
else
{
lean_dec_ref(v_fst_303_);
lean_dec_ref(v_snd_302_);
lean_dec_ref(v_fst_301_);
lean_dec(v_fst_300_);
lean_dec(v_pi_299_);
return v___x_320_;
}
}
}
v___jp_309_:
{
size_t v___x_311_; size_t v___x_312_; 
v___x_311_ = ((size_t)1ULL);
v___x_312_ = lean_usize_add(v_i_306_, v___x_311_);
v_i_306_ = v___x_312_;
v_b_307_ = v_a_310_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__8___boxed(lean_object* v___x_479_, lean_object* v___x_480_, lean_object* v_pi_481_, lean_object* v_fst_482_, lean_object* v_fst_483_, lean_object* v_snd_484_, lean_object* v_fst_485_, lean_object* v_as_486_, lean_object* v_sz_487_, lean_object* v_i_488_, lean_object* v_b_489_, lean_object* v___y_490_){
_start:
{
size_t v_sz_boxed_491_; size_t v_i_boxed_492_; lean_object* v_res_493_; 
v_sz_boxed_491_ = lean_unbox_usize(v_sz_487_);
lean_dec(v_sz_487_);
v_i_boxed_492_ = lean_unbox_usize(v_i_488_);
lean_dec(v_i_488_);
v_res_493_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__8(v___x_479_, v___x_480_, v_pi_481_, v_fst_482_, v_fst_483_, v_snd_484_, v_fst_485_, v_as_486_, v_sz_boxed_491_, v_i_boxed_492_, v_b_489_);
lean_dec_ref(v_as_486_);
lean_dec(v___x_480_);
lean_dec(v___x_479_);
return v_res_493_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00main_spec__0___redArg(lean_object* v_fst_495_, lean_object* v_fst_496_, lean_object* v_fst_497_, lean_object* v_snd_498_, lean_object* v_a_499_, lean_object* v_as_x27_500_, lean_object* v_b_501_){
_start:
{
if (lean_obj_tag(v_as_x27_500_) == 0)
{
lean_object* v___x_503_; 
lean_dec_ref(v_a_499_);
lean_dec_ref(v_snd_498_);
lean_dec_ref(v_fst_497_);
lean_dec(v_fst_496_);
lean_dec_ref(v_fst_495_);
v___x_503_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_503_, 0, v_b_501_);
return v___x_503_;
}
else
{
lean_object* v_head_504_; lean_object* v_tail_505_; lean_object* v___x_506_; lean_object* v_snd_507_; lean_object* v_fst_508_; lean_object* v_fst_509_; lean_object* v_snd_510_; lean_object* v___x_511_; lean_object* v___x_512_; lean_object* v___x_513_; lean_object* v___x_514_; lean_object* v___x_515_; lean_object* v___x_516_; lean_object* v___x_517_; lean_object* v___x_518_; lean_object* v___x_519_; lean_object* v___x_520_; lean_object* v___x_521_; lean_object* v___x_522_; lean_object* v___x_523_; lean_object* v___x_524_; 
v_head_504_ = lean_ctor_get(v_as_x27_500_, 0);
v_tail_505_ = lean_ctor_get(v_as_x27_500_, 1);
lean_inc_ref(v_a_499_);
lean_inc_n(v_head_504_, 2);
lean_inc_ref(v_snd_498_);
lean_inc_ref(v_fst_497_);
lean_inc_n(v_fst_496_, 2);
lean_inc_ref(v_fst_495_);
v___x_506_ = l_bestAt(v_fst_495_, v_fst_496_, v_fst_497_, v_snd_498_, v_head_504_, v_a_499_);
v_snd_507_ = lean_ctor_get(v___x_506_, 1);
lean_inc(v_snd_507_);
v_fst_508_ = lean_ctor_get(v___x_506_, 0);
lean_inc(v_fst_508_);
lean_dec_ref(v___x_506_);
v_fst_509_ = lean_ctor_get(v_snd_507_, 0);
lean_inc(v_fst_509_);
v_snd_510_ = lean_ctor_get(v_snd_507_, 1);
lean_inc(v_snd_510_);
lean_dec(v_snd_507_);
v___x_511_ = ((lean_object*)(l_fmtBest___closed__1));
v___x_512_ = ((lean_object*)(l_List_forIn_x27_loop___at___00main_spec__0___redArg___closed__0));
v___x_513_ = l_Nat_reprFast(v_head_504_);
v___x_514_ = lean_string_append(v___x_512_, v___x_513_);
lean_dec_ref(v___x_513_);
v___x_515_ = lean_string_append(v___x_514_, v___x_511_);
v___x_516_ = l_Nat_reprFast(v_fst_508_);
v___x_517_ = lean_string_append(v___x_515_, v___x_516_);
lean_dec_ref(v___x_516_);
v___x_518_ = lean_string_append(v___x_517_, v___x_511_);
v___x_519_ = l_Nat_reprFast(v_fst_509_);
v___x_520_ = lean_string_append(v___x_518_, v___x_519_);
lean_dec_ref(v___x_519_);
v___x_521_ = lean_string_append(v___x_520_, v___x_511_);
v___x_522_ = l_fmtBest(v_fst_496_, v_snd_510_);
v___x_523_ = lean_string_append(v___x_521_, v___x_522_);
lean_dec_ref(v___x_522_);
v___x_524_ = lean_string_append(v_b_501_, v___x_523_);
lean_dec_ref(v___x_523_);
v_as_x27_500_ = v_tail_505_;
v_b_501_ = v___x_524_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00main_spec__0___redArg___boxed(lean_object* v_fst_526_, lean_object* v_fst_527_, lean_object* v_fst_528_, lean_object* v_snd_529_, lean_object* v_a_530_, lean_object* v_as_x27_531_, lean_object* v_b_532_, lean_object* v___y_533_){
_start:
{
lean_object* v_res_534_; 
v_res_534_ = l_List_forIn_x27_loop___at___00main_spec__0___redArg(v_fst_526_, v_fst_527_, v_fst_528_, v_snd_529_, v_a_530_, v_as_x27_531_, v_b_532_);
lean_dec(v_as_x27_531_);
return v_res_534_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00main_spec__1___redArg(lean_object* v_fst_538_, lean_object* v_fst_539_, lean_object* v_fst_540_, lean_object* v_snd_541_, lean_object* v_a_542_, lean_object* v___x_543_, lean_object* v_as_x27_544_, uint8_t v_b_545_){
_start:
{
if (lean_obj_tag(v_as_x27_544_) == 0)
{
lean_object* v___x_547_; lean_object* v___x_548_; 
lean_dec_ref(v___x_543_);
lean_dec_ref(v_a_542_);
lean_dec_ref(v_snd_541_);
lean_dec_ref(v_fst_540_);
lean_dec(v_fst_539_);
lean_dec_ref(v_fst_538_);
v___x_547_ = lean_box(v_b_545_);
v___x_548_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_548_, 0, v___x_547_);
return v___x_548_;
}
else
{
if (v_b_545_ == 0)
{
lean_object* v_head_549_; lean_object* v_tail_550_; lean_object* v___x_551_; lean_object* v_snd_552_; lean_object* v_fst_553_; lean_object* v_fst_554_; lean_object* v_snd_555_; lean_object* v_nb_556_; uint8_t v_done_557_; 
v_head_549_ = lean_ctor_get(v_as_x27_544_, 0);
v_tail_550_ = lean_ctor_get(v_as_x27_544_, 1);
lean_inc_ref(v_a_542_);
lean_inc(v_head_549_);
lean_inc_ref(v_snd_541_);
lean_inc_ref(v_fst_540_);
lean_inc(v_fst_539_);
lean_inc_ref(v_fst_538_);
v___x_551_ = l_bestAt(v_fst_538_, v_fst_539_, v_fst_540_, v_snd_541_, v_head_549_, v_a_542_);
v_snd_552_ = lean_ctor_get(v___x_551_, 1);
lean_inc(v_snd_552_);
v_fst_553_ = lean_ctor_get(v___x_551_, 0);
lean_inc(v_fst_553_);
lean_dec_ref(v___x_551_);
v_fst_554_ = lean_ctor_get(v_snd_552_, 0);
lean_inc(v_fst_554_);
v_snd_555_ = lean_ctor_get(v_snd_552_, 1);
lean_inc(v_snd_555_);
lean_dec(v_snd_552_);
v_nb_556_ = lean_unsigned_to_nat(0u);
v_done_557_ = lean_nat_dec_lt(v_nb_556_, v_fst_554_);
if (v_done_557_ == 0)
{
lean_dec(v_snd_555_);
lean_dec(v_fst_554_);
lean_dec(v_fst_553_);
v_as_x27_544_ = v_tail_550_;
goto _start;
}
else
{
lean_object* v___x_559_; lean_object* v___x_560_; lean_object* v___x_561_; lean_object* v___x_562_; lean_object* v___x_563_; lean_object* v___x_564_; lean_object* v___x_565_; lean_object* v___x_566_; lean_object* v___x_567_; lean_object* v___x_568_; lean_object* v___x_569_; lean_object* v___x_570_; lean_object* v___x_571_; lean_object* v___x_572_; lean_object* v___x_573_; lean_object* v___x_574_; lean_object* v___x_575_; 
v___x_559_ = ((lean_object*)(l_List_forIn_x27_loop___at___00main_spec__1___redArg___closed__0));
lean_inc_ref(v___x_543_);
v___x_560_ = lean_string_append(v___x_543_, v___x_559_);
lean_inc(v_head_549_);
v___x_561_ = l_Nat_reprFast(v_head_549_);
v___x_562_ = lean_string_append(v___x_560_, v___x_561_);
lean_dec_ref(v___x_561_);
v___x_563_ = ((lean_object*)(l_List_forIn_x27_loop___at___00main_spec__1___redArg___closed__1));
v___x_564_ = lean_string_append(v___x_562_, v___x_563_);
v___x_565_ = l_Nat_reprFast(v_fst_553_);
v___x_566_ = lean_string_append(v___x_564_, v___x_565_);
lean_dec_ref(v___x_565_);
v___x_567_ = ((lean_object*)(l_List_forIn_x27_loop___at___00main_spec__1___redArg___closed__2));
v___x_568_ = lean_string_append(v___x_566_, v___x_567_);
v___x_569_ = l_Nat_reprFast(v_fst_554_);
v___x_570_ = lean_string_append(v___x_568_, v___x_569_);
lean_dec_ref(v___x_569_);
v___x_571_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__8___closed__13));
v___x_572_ = lean_string_append(v___x_570_, v___x_571_);
lean_inc(v_fst_539_);
v___x_573_ = l_fmtBest(v_fst_539_, v_snd_555_);
v___x_574_ = lean_string_append(v___x_572_, v___x_573_);
lean_dec_ref(v___x_573_);
v___x_575_ = lp_batteries_IO_println___at___00Batteries_Tactic_Lint_lintCore_spec__3(v___x_574_);
if (lean_obj_tag(v___x_575_) == 0)
{
lean_dec_ref_known(v___x_575_, 1);
v_as_x27_544_ = v_tail_550_;
v_b_545_ = v_done_557_;
goto _start;
}
else
{
lean_object* v_a_577_; lean_object* v___x_579_; uint8_t v_isShared_580_; uint8_t v_isSharedCheck_584_; 
lean_dec_ref(v___x_543_);
lean_dec_ref(v_a_542_);
lean_dec_ref(v_snd_541_);
lean_dec_ref(v_fst_540_);
lean_dec(v_fst_539_);
lean_dec_ref(v_fst_538_);
v_a_577_ = lean_ctor_get(v___x_575_, 0);
v_isSharedCheck_584_ = !lean_is_exclusive(v___x_575_);
if (v_isSharedCheck_584_ == 0)
{
v___x_579_ = v___x_575_;
v_isShared_580_ = v_isSharedCheck_584_;
goto v_resetjp_578_;
}
else
{
lean_inc(v_a_577_);
lean_dec(v___x_575_);
v___x_579_ = lean_box(0);
v_isShared_580_ = v_isSharedCheck_584_;
goto v_resetjp_578_;
}
v_resetjp_578_:
{
lean_object* v___x_582_; 
if (v_isShared_580_ == 0)
{
v___x_582_ = v___x_579_;
goto v_reusejp_581_;
}
else
{
lean_object* v_reuseFailAlloc_583_; 
v_reuseFailAlloc_583_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_583_, 0, v_a_577_);
v___x_582_ = v_reuseFailAlloc_583_;
goto v_reusejp_581_;
}
v_reusejp_581_:
{
return v___x_582_;
}
}
}
}
}
else
{
lean_object* v_tail_585_; 
v_tail_585_ = lean_ctor_get(v_as_x27_544_, 1);
v_as_x27_544_ = v_tail_585_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00main_spec__1___redArg___boxed(lean_object* v_fst_587_, lean_object* v_fst_588_, lean_object* v_fst_589_, lean_object* v_snd_590_, lean_object* v_a_591_, lean_object* v___x_592_, lean_object* v_as_x27_593_, lean_object* v_b_594_, lean_object* v___y_595_){
_start:
{
uint8_t v_b_boxed_596_; lean_object* v_res_597_; 
v_b_boxed_596_ = lean_unbox(v_b_594_);
v_res_597_ = l_List_forIn_x27_loop___at___00main_spec__1___redArg(v_fst_587_, v_fst_588_, v_fst_589_, v_snd_590_, v_a_591_, v___x_592_, v_as_x27_593_, v_b_boxed_596_);
lean_dec(v_as_x27_593_);
return v_res_597_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00main_spec__2_spec__2___redArg(lean_object* v_pi_624_, lean_object* v_mode_625_, lean_object* v_fst_626_, lean_object* v_fst_627_, lean_object* v_fst_628_, lean_object* v_snd_629_, lean_object* v_as_x27_630_, lean_object* v_b_631_){
_start:
{
if (lean_obj_tag(v_as_x27_630_) == 0)
{
lean_object* v___x_633_; 
lean_dec_ref(v_snd_629_);
lean_dec_ref(v_fst_628_);
lean_dec(v_fst_627_);
lean_dec_ref(v_fst_626_);
lean_dec(v_pi_624_);
v___x_633_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_633_, 0, v_b_631_);
return v___x_633_;
}
else
{
lean_object* v_head_634_; lean_object* v_snd_635_; lean_object* v_tail_636_; lean_object* v_fst_637_; lean_object* v_fst_638_; lean_object* v_snd_639_; lean_object* v___x_640_; lean_object* v___x_641_; lean_object* v_num_642_; lean_object* v___x_643_; lean_object* v_num_644_; lean_object* v___x_645_; lean_object* v_num_646_; lean_object* v___x_647_; lean_object* v___x_662_; lean_object* v___x_663_; lean_object* v___x_664_; lean_object* v___x_665_; lean_object* v___x_666_; lean_object* v___x_667_; lean_object* v___x_668_; lean_object* v___x_669_; lean_object* v___x_670_; lean_object* v___x_671_; lean_object* v___x_672_; lean_object* v___x_673_; lean_object* v___x_674_; lean_object* v___x_675_; uint8_t v___x_676_; 
v_head_634_ = lean_ctor_get(v_as_x27_630_, 0);
v_snd_635_ = lean_ctor_get(v_head_634_, 1);
v_tail_636_ = lean_ctor_get(v_as_x27_630_, 1);
v_fst_637_ = lean_ctor_get(v_head_634_, 0);
v_fst_638_ = lean_ctor_get(v_snd_635_, 0);
v_snd_639_ = lean_ctor_get(v_snd_635_, 1);
v___x_640_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__8___closed__4, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__8___closed__4_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__8___closed__4);
v___x_641_ = l_Rat_mul(v_fst_637_, v___x_640_);
v_num_642_ = lean_ctor_get(v___x_641_, 0);
lean_inc(v_num_642_);
lean_dec_ref(v___x_641_);
v___x_643_ = l_Rat_mul(v_fst_638_, v___x_640_);
v_num_644_ = lean_ctor_get(v___x_643_, 0);
lean_inc(v_num_644_);
lean_dec_ref(v___x_643_);
v___x_645_ = l_Rat_mul(v_snd_639_, v___x_640_);
v_num_646_ = lean_ctor_get(v___x_645_, 0);
lean_inc(v_num_646_);
lean_dec_ref(v___x_645_);
v___x_647_ = lean_unsigned_to_nat(1u);
lean_inc(v_pi_624_);
v___x_662_ = l_Nat_reprFast(v_pi_624_);
v___x_663_ = ((lean_object*)(l_fmtBest___closed__1));
v___x_664_ = lean_string_append(v___x_662_, v___x_663_);
lean_inc(v_b_631_);
v___x_665_ = l_Nat_reprFast(v_b_631_);
v___x_666_ = lean_string_append(v___x_664_, v___x_665_);
lean_dec_ref(v___x_665_);
v___x_667_ = lean_string_append(v___x_666_, v___x_663_);
v___x_668_ = l_Int_repr(v_num_642_);
lean_dec(v_num_642_);
v___x_669_ = lean_string_append(v___x_667_, v___x_668_);
lean_dec_ref(v___x_668_);
v___x_670_ = lean_string_append(v___x_669_, v___x_663_);
v___x_671_ = l_Int_repr(v_num_644_);
lean_dec(v_num_644_);
v___x_672_ = lean_string_append(v___x_670_, v___x_671_);
lean_dec_ref(v___x_671_);
v___x_673_ = lean_string_append(v___x_672_, v___x_663_);
v___x_674_ = l_Int_repr(v_num_646_);
lean_dec(v_num_646_);
v___x_675_ = lean_string_append(v___x_673_, v___x_674_);
lean_dec_ref(v___x_674_);
lean_inc(v_head_634_);
v___x_676_ = lp_erdos883_Erdos883_Asym_Box_isStrip(v_head_634_);
if (v___x_676_ == 0)
{
lean_object* v_nb_677_; uint8_t v___x_678_; 
v_nb_677_ = lean_unsigned_to_nat(0u);
v___x_678_ = lean_nat_dec_eq(v_mode_625_, v_nb_677_);
if (v___x_678_ == 0)
{
lean_object* v___x_679_; lean_object* v___x_680_; lean_object* v_a_681_; lean_object* v___x_682_; 
v___x_679_ = ((lean_object*)(l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00main_spec__2_spec__2___redArg___closed__3));
lean_inc(v_head_634_);
lean_inc_ref(v_snd_629_);
lean_inc_ref(v_fst_628_);
lean_inc(v_fst_627_);
lean_inc_ref(v_fst_626_);
v___x_680_ = l_List_forIn_x27_loop___at___00main_spec__0___redArg(v_fst_626_, v_fst_627_, v_fst_628_, v_snd_629_, v_head_634_, v___x_679_, v___x_675_);
v_a_681_ = lean_ctor_get(v___x_680_, 0);
lean_inc(v_a_681_);
lean_dec_ref(v___x_680_);
v___x_682_ = lp_batteries_IO_println___at___00Batteries_Tactic_Lint_lintCore_spec__3(v_a_681_);
if (lean_obj_tag(v___x_682_) == 0)
{
lean_dec_ref_known(v___x_682_, 1);
goto v___jp_648_;
}
else
{
lean_object* v_a_683_; lean_object* v___x_685_; uint8_t v_isShared_686_; uint8_t v_isSharedCheck_690_; 
lean_dec(v_b_631_);
lean_dec_ref(v_snd_629_);
lean_dec_ref(v_fst_628_);
lean_dec(v_fst_627_);
lean_dec_ref(v_fst_626_);
lean_dec(v_pi_624_);
v_a_683_ = lean_ctor_get(v___x_682_, 0);
v_isSharedCheck_690_ = !lean_is_exclusive(v___x_682_);
if (v_isSharedCheck_690_ == 0)
{
v___x_685_ = v___x_682_;
v_isShared_686_ = v_isSharedCheck_690_;
goto v_resetjp_684_;
}
else
{
lean_inc(v_a_683_);
lean_dec(v___x_682_);
v___x_685_ = lean_box(0);
v_isShared_686_ = v_isSharedCheck_690_;
goto v_resetjp_684_;
}
v_resetjp_684_:
{
lean_object* v___x_688_; 
if (v_isShared_686_ == 0)
{
v___x_688_ = v___x_685_;
goto v_reusejp_687_;
}
else
{
lean_object* v_reuseFailAlloc_689_; 
v_reuseFailAlloc_689_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_689_, 0, v_a_683_);
v___x_688_ = v_reuseFailAlloc_689_;
goto v_reusejp_687_;
}
v_reusejp_687_:
{
return v___x_688_;
}
}
}
}
else
{
lean_object* v___x_691_; lean_object* v___x_692_; 
v___x_691_ = ((lean_object*)(l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00main_spec__2_spec__2___redArg___closed__7));
lean_inc_ref(v___x_675_);
lean_inc(v_head_634_);
lean_inc_ref(v_snd_629_);
lean_inc_ref(v_fst_628_);
lean_inc(v_fst_627_);
lean_inc_ref(v_fst_626_);
v___x_692_ = l_List_forIn_x27_loop___at___00main_spec__1___redArg(v_fst_626_, v_fst_627_, v_fst_628_, v_snd_629_, v_head_634_, v___x_675_, v___x_691_, v___x_676_);
if (lean_obj_tag(v___x_692_) == 0)
{
lean_object* v_a_693_; uint8_t v___x_694_; 
v_a_693_ = lean_ctor_get(v___x_692_, 0);
lean_inc(v_a_693_);
lean_dec_ref_known(v___x_692_, 1);
v___x_694_ = lean_unbox(v_a_693_);
lean_dec(v_a_693_);
if (v___x_694_ == 0)
{
lean_object* v___x_695_; lean_object* v___x_696_; lean_object* v___x_697_; 
v___x_695_ = ((lean_object*)(l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00main_spec__2_spec__2___redArg___closed__8));
v___x_696_ = lean_string_append(v___x_675_, v___x_695_);
v___x_697_ = lp_batteries_IO_println___at___00Batteries_Tactic_Lint_lintCore_spec__3(v___x_696_);
if (lean_obj_tag(v___x_697_) == 0)
{
lean_dec_ref_known(v___x_697_, 1);
goto v___jp_648_;
}
else
{
lean_object* v_a_698_; lean_object* v___x_700_; uint8_t v_isShared_701_; uint8_t v_isSharedCheck_705_; 
lean_dec(v_b_631_);
lean_dec_ref(v_snd_629_);
lean_dec_ref(v_fst_628_);
lean_dec(v_fst_627_);
lean_dec_ref(v_fst_626_);
lean_dec(v_pi_624_);
v_a_698_ = lean_ctor_get(v___x_697_, 0);
v_isSharedCheck_705_ = !lean_is_exclusive(v___x_697_);
if (v_isSharedCheck_705_ == 0)
{
v___x_700_ = v___x_697_;
v_isShared_701_ = v_isSharedCheck_705_;
goto v_resetjp_699_;
}
else
{
lean_inc(v_a_698_);
lean_dec(v___x_697_);
v___x_700_ = lean_box(0);
v_isShared_701_ = v_isSharedCheck_705_;
goto v_resetjp_699_;
}
v_resetjp_699_:
{
lean_object* v___x_703_; 
if (v_isShared_701_ == 0)
{
v___x_703_ = v___x_700_;
goto v_reusejp_702_;
}
else
{
lean_object* v_reuseFailAlloc_704_; 
v_reuseFailAlloc_704_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_704_, 0, v_a_698_);
v___x_703_ = v_reuseFailAlloc_704_;
goto v_reusejp_702_;
}
v_reusejp_702_:
{
return v___x_703_;
}
}
}
}
else
{
lean_dec_ref(v___x_675_);
goto v___jp_648_;
}
}
else
{
lean_object* v_a_706_; lean_object* v___x_708_; uint8_t v_isShared_709_; uint8_t v_isSharedCheck_713_; 
lean_dec_ref(v___x_675_);
lean_dec(v_b_631_);
lean_dec_ref(v_snd_629_);
lean_dec_ref(v_fst_628_);
lean_dec(v_fst_627_);
lean_dec_ref(v_fst_626_);
lean_dec(v_pi_624_);
v_a_706_ = lean_ctor_get(v___x_692_, 0);
v_isSharedCheck_713_ = !lean_is_exclusive(v___x_692_);
if (v_isSharedCheck_713_ == 0)
{
v___x_708_ = v___x_692_;
v_isShared_709_ = v_isSharedCheck_713_;
goto v_resetjp_707_;
}
else
{
lean_inc(v_a_706_);
lean_dec(v___x_692_);
v___x_708_ = lean_box(0);
v_isShared_709_ = v_isSharedCheck_713_;
goto v_resetjp_707_;
}
v_resetjp_707_:
{
lean_object* v___x_711_; 
if (v_isShared_709_ == 0)
{
v___x_711_ = v___x_708_;
goto v_reusejp_710_;
}
else
{
lean_object* v_reuseFailAlloc_712_; 
v_reuseFailAlloc_712_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_712_, 0, v_a_706_);
v___x_711_ = v_reuseFailAlloc_712_;
goto v_reusejp_710_;
}
v_reusejp_710_:
{
return v___x_711_;
}
}
}
}
}
else
{
lean_object* v___x_714_; lean_object* v___x_715_; lean_object* v___x_716_; 
v___x_714_ = ((lean_object*)(l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00main_spec__2_spec__2___redArg___closed__9));
v___x_715_ = lean_string_append(v___x_675_, v___x_714_);
v___x_716_ = lp_batteries_IO_println___at___00Batteries_Tactic_Lint_lintCore_spec__3(v___x_715_);
if (lean_obj_tag(v___x_716_) == 0)
{
lean_dec_ref_known(v___x_716_, 1);
goto v___jp_648_;
}
else
{
lean_object* v_a_717_; lean_object* v___x_719_; uint8_t v_isShared_720_; uint8_t v_isSharedCheck_724_; 
lean_dec(v_b_631_);
lean_dec_ref(v_snd_629_);
lean_dec_ref(v_fst_628_);
lean_dec(v_fst_627_);
lean_dec_ref(v_fst_626_);
lean_dec(v_pi_624_);
v_a_717_ = lean_ctor_get(v___x_716_, 0);
v_isSharedCheck_724_ = !lean_is_exclusive(v___x_716_);
if (v_isSharedCheck_724_ == 0)
{
v___x_719_ = v___x_716_;
v_isShared_720_ = v_isSharedCheck_724_;
goto v_resetjp_718_;
}
else
{
lean_inc(v_a_717_);
lean_dec(v___x_716_);
v___x_719_ = lean_box(0);
v_isShared_720_ = v_isSharedCheck_724_;
goto v_resetjp_718_;
}
v_resetjp_718_:
{
lean_object* v___x_722_; 
if (v_isShared_720_ == 0)
{
v___x_722_ = v___x_719_;
goto v_reusejp_721_;
}
else
{
lean_object* v_reuseFailAlloc_723_; 
v_reuseFailAlloc_723_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_723_, 0, v_a_717_);
v___x_722_ = v_reuseFailAlloc_723_;
goto v_reusejp_721_;
}
v_reusejp_721_:
{
return v___x_722_;
}
}
}
}
v___jp_648_:
{
lean_object* v___x_649_; lean_object* v_flush_650_; lean_object* v___x_651_; 
v___x_649_ = lean_get_stdout();
v_flush_650_ = lean_ctor_get(v___x_649_, 0);
lean_inc_ref(v_flush_650_);
lean_dec_ref(v___x_649_);
v___x_651_ = lean_apply_1(v_flush_650_, lean_box(0));
if (lean_obj_tag(v___x_651_) == 0)
{
lean_object* v___x_652_; 
lean_dec_ref_known(v___x_651_, 1);
v___x_652_ = lean_nat_add(v_b_631_, v___x_647_);
lean_dec(v_b_631_);
v_as_x27_630_ = v_tail_636_;
v_b_631_ = v___x_652_;
goto _start;
}
else
{
lean_object* v_a_654_; lean_object* v___x_656_; uint8_t v_isShared_657_; uint8_t v_isSharedCheck_661_; 
lean_dec(v_b_631_);
lean_dec_ref(v_snd_629_);
lean_dec_ref(v_fst_628_);
lean_dec(v_fst_627_);
lean_dec_ref(v_fst_626_);
lean_dec(v_pi_624_);
v_a_654_ = lean_ctor_get(v___x_651_, 0);
v_isSharedCheck_661_ = !lean_is_exclusive(v___x_651_);
if (v_isSharedCheck_661_ == 0)
{
v___x_656_ = v___x_651_;
v_isShared_657_ = v_isSharedCheck_661_;
goto v_resetjp_655_;
}
else
{
lean_inc(v_a_654_);
lean_dec(v___x_651_);
v___x_656_ = lean_box(0);
v_isShared_657_ = v_isSharedCheck_661_;
goto v_resetjp_655_;
}
v_resetjp_655_:
{
lean_object* v___x_659_; 
if (v_isShared_657_ == 0)
{
v___x_659_ = v___x_656_;
goto v_reusejp_658_;
}
else
{
lean_object* v_reuseFailAlloc_660_; 
v_reuseFailAlloc_660_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_660_, 0, v_a_654_);
v___x_659_ = v_reuseFailAlloc_660_;
goto v_reusejp_658_;
}
v_reusejp_658_:
{
return v___x_659_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00main_spec__2_spec__2___redArg___boxed(lean_object* v_pi_725_, lean_object* v_mode_726_, lean_object* v_fst_727_, lean_object* v_fst_728_, lean_object* v_fst_729_, lean_object* v_snd_730_, lean_object* v_as_x27_731_, lean_object* v_b_732_, lean_object* v___y_733_){
_start:
{
lean_object* v_res_734_; 
v_res_734_ = l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00main_spec__2_spec__2___redArg(v_pi_725_, v_mode_726_, v_fst_727_, v_fst_728_, v_fst_729_, v_snd_730_, v_as_x27_731_, v_b_732_);
lean_dec(v_as_x27_731_);
lean_dec(v_mode_726_);
return v_res_734_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00main_spec__2___redArg(lean_object* v_pi_735_, lean_object* v_fst_736_, lean_object* v_fst_737_, lean_object* v_fst_738_, lean_object* v_snd_739_, lean_object* v_mode_740_, lean_object* v_as_741_, lean_object* v_as_x27_742_, lean_object* v_b_743_){
_start:
{
if (lean_obj_tag(v_as_x27_742_) == 0)
{
lean_object* v___x_745_; 
lean_dec_ref(v_snd_739_);
lean_dec_ref(v_fst_738_);
lean_dec(v_fst_737_);
lean_dec_ref(v_fst_736_);
lean_dec(v_pi_735_);
v___x_745_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_745_, 0, v_b_743_);
return v___x_745_;
}
else
{
lean_object* v_head_746_; lean_object* v_snd_747_; lean_object* v_tail_748_; lean_object* v_fst_749_; lean_object* v_fst_750_; lean_object* v_snd_751_; lean_object* v___x_752_; lean_object* v___x_753_; lean_object* v_num_754_; lean_object* v___x_755_; lean_object* v_num_756_; lean_object* v___x_757_; lean_object* v_num_758_; lean_object* v___x_759_; lean_object* v___x_774_; lean_object* v___x_775_; lean_object* v___x_776_; lean_object* v___x_777_; lean_object* v___x_778_; lean_object* v___x_779_; lean_object* v___x_780_; lean_object* v___x_781_; lean_object* v___x_782_; lean_object* v___x_783_; lean_object* v___x_784_; lean_object* v___x_785_; lean_object* v___x_786_; lean_object* v___x_787_; uint8_t v___x_788_; 
v_head_746_ = lean_ctor_get(v_as_x27_742_, 0);
v_snd_747_ = lean_ctor_get(v_head_746_, 1);
v_tail_748_ = lean_ctor_get(v_as_x27_742_, 1);
v_fst_749_ = lean_ctor_get(v_head_746_, 0);
v_fst_750_ = lean_ctor_get(v_snd_747_, 0);
v_snd_751_ = lean_ctor_get(v_snd_747_, 1);
v___x_752_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__8___closed__4, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__8___closed__4_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__8___closed__4);
v___x_753_ = l_Rat_mul(v_fst_749_, v___x_752_);
v_num_754_ = lean_ctor_get(v___x_753_, 0);
lean_inc(v_num_754_);
lean_dec_ref(v___x_753_);
v___x_755_ = l_Rat_mul(v_fst_750_, v___x_752_);
v_num_756_ = lean_ctor_get(v___x_755_, 0);
lean_inc(v_num_756_);
lean_dec_ref(v___x_755_);
v___x_757_ = l_Rat_mul(v_snd_751_, v___x_752_);
v_num_758_ = lean_ctor_get(v___x_757_, 0);
lean_inc(v_num_758_);
lean_dec_ref(v___x_757_);
v___x_759_ = lean_unsigned_to_nat(1u);
lean_inc(v_pi_735_);
v___x_774_ = l_Nat_reprFast(v_pi_735_);
v___x_775_ = ((lean_object*)(l_fmtBest___closed__1));
v___x_776_ = lean_string_append(v___x_774_, v___x_775_);
lean_inc(v_b_743_);
v___x_777_ = l_Nat_reprFast(v_b_743_);
v___x_778_ = lean_string_append(v___x_776_, v___x_777_);
lean_dec_ref(v___x_777_);
v___x_779_ = lean_string_append(v___x_778_, v___x_775_);
v___x_780_ = l_Int_repr(v_num_754_);
lean_dec(v_num_754_);
v___x_781_ = lean_string_append(v___x_779_, v___x_780_);
lean_dec_ref(v___x_780_);
v___x_782_ = lean_string_append(v___x_781_, v___x_775_);
v___x_783_ = l_Int_repr(v_num_756_);
lean_dec(v_num_756_);
v___x_784_ = lean_string_append(v___x_782_, v___x_783_);
lean_dec_ref(v___x_783_);
v___x_785_ = lean_string_append(v___x_784_, v___x_775_);
v___x_786_ = l_Int_repr(v_num_758_);
lean_dec(v_num_758_);
v___x_787_ = lean_string_append(v___x_785_, v___x_786_);
lean_dec_ref(v___x_786_);
lean_inc(v_head_746_);
v___x_788_ = lp_erdos883_Erdos883_Asym_Box_isStrip(v_head_746_);
if (v___x_788_ == 0)
{
lean_object* v_nb_789_; uint8_t v___x_790_; 
v_nb_789_ = lean_unsigned_to_nat(0u);
v___x_790_ = lean_nat_dec_eq(v_mode_740_, v_nb_789_);
if (v___x_790_ == 0)
{
lean_object* v___x_791_; lean_object* v___x_792_; lean_object* v_a_793_; lean_object* v___x_794_; 
v___x_791_ = ((lean_object*)(l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00main_spec__2_spec__2___redArg___closed__3));
lean_inc(v_head_746_);
lean_inc_ref(v_snd_739_);
lean_inc_ref(v_fst_738_);
lean_inc(v_fst_737_);
lean_inc_ref(v_fst_736_);
v___x_792_ = l_List_forIn_x27_loop___at___00main_spec__0___redArg(v_fst_736_, v_fst_737_, v_fst_738_, v_snd_739_, v_head_746_, v___x_791_, v___x_787_);
v_a_793_ = lean_ctor_get(v___x_792_, 0);
lean_inc(v_a_793_);
lean_dec_ref(v___x_792_);
v___x_794_ = lp_batteries_IO_println___at___00Batteries_Tactic_Lint_lintCore_spec__3(v_a_793_);
if (lean_obj_tag(v___x_794_) == 0)
{
lean_dec_ref_known(v___x_794_, 1);
goto v___jp_760_;
}
else
{
lean_object* v_a_795_; lean_object* v___x_797_; uint8_t v_isShared_798_; uint8_t v_isSharedCheck_802_; 
lean_dec(v_b_743_);
lean_dec_ref(v_snd_739_);
lean_dec_ref(v_fst_738_);
lean_dec(v_fst_737_);
lean_dec_ref(v_fst_736_);
lean_dec(v_pi_735_);
v_a_795_ = lean_ctor_get(v___x_794_, 0);
v_isSharedCheck_802_ = !lean_is_exclusive(v___x_794_);
if (v_isSharedCheck_802_ == 0)
{
v___x_797_ = v___x_794_;
v_isShared_798_ = v_isSharedCheck_802_;
goto v_resetjp_796_;
}
else
{
lean_inc(v_a_795_);
lean_dec(v___x_794_);
v___x_797_ = lean_box(0);
v_isShared_798_ = v_isSharedCheck_802_;
goto v_resetjp_796_;
}
v_resetjp_796_:
{
lean_object* v___x_800_; 
if (v_isShared_798_ == 0)
{
v___x_800_ = v___x_797_;
goto v_reusejp_799_;
}
else
{
lean_object* v_reuseFailAlloc_801_; 
v_reuseFailAlloc_801_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_801_, 0, v_a_795_);
v___x_800_ = v_reuseFailAlloc_801_;
goto v_reusejp_799_;
}
v_reusejp_799_:
{
return v___x_800_;
}
}
}
}
else
{
lean_object* v___x_803_; lean_object* v___x_804_; 
v___x_803_ = ((lean_object*)(l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00main_spec__2_spec__2___redArg___closed__7));
lean_inc_ref(v___x_787_);
lean_inc(v_head_746_);
lean_inc_ref(v_snd_739_);
lean_inc_ref(v_fst_738_);
lean_inc(v_fst_737_);
lean_inc_ref(v_fst_736_);
v___x_804_ = l_List_forIn_x27_loop___at___00main_spec__1___redArg(v_fst_736_, v_fst_737_, v_fst_738_, v_snd_739_, v_head_746_, v___x_787_, v___x_803_, v___x_788_);
if (lean_obj_tag(v___x_804_) == 0)
{
lean_object* v_a_805_; uint8_t v___x_806_; 
v_a_805_ = lean_ctor_get(v___x_804_, 0);
lean_inc(v_a_805_);
lean_dec_ref_known(v___x_804_, 1);
v___x_806_ = lean_unbox(v_a_805_);
lean_dec(v_a_805_);
if (v___x_806_ == 0)
{
lean_object* v___x_807_; lean_object* v___x_808_; lean_object* v___x_809_; 
v___x_807_ = ((lean_object*)(l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00main_spec__2_spec__2___redArg___closed__8));
v___x_808_ = lean_string_append(v___x_787_, v___x_807_);
v___x_809_ = lp_batteries_IO_println___at___00Batteries_Tactic_Lint_lintCore_spec__3(v___x_808_);
if (lean_obj_tag(v___x_809_) == 0)
{
lean_dec_ref_known(v___x_809_, 1);
goto v___jp_760_;
}
else
{
lean_object* v_a_810_; lean_object* v___x_812_; uint8_t v_isShared_813_; uint8_t v_isSharedCheck_817_; 
lean_dec(v_b_743_);
lean_dec_ref(v_snd_739_);
lean_dec_ref(v_fst_738_);
lean_dec(v_fst_737_);
lean_dec_ref(v_fst_736_);
lean_dec(v_pi_735_);
v_a_810_ = lean_ctor_get(v___x_809_, 0);
v_isSharedCheck_817_ = !lean_is_exclusive(v___x_809_);
if (v_isSharedCheck_817_ == 0)
{
v___x_812_ = v___x_809_;
v_isShared_813_ = v_isSharedCheck_817_;
goto v_resetjp_811_;
}
else
{
lean_inc(v_a_810_);
lean_dec(v___x_809_);
v___x_812_ = lean_box(0);
v_isShared_813_ = v_isSharedCheck_817_;
goto v_resetjp_811_;
}
v_resetjp_811_:
{
lean_object* v___x_815_; 
if (v_isShared_813_ == 0)
{
v___x_815_ = v___x_812_;
goto v_reusejp_814_;
}
else
{
lean_object* v_reuseFailAlloc_816_; 
v_reuseFailAlloc_816_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_816_, 0, v_a_810_);
v___x_815_ = v_reuseFailAlloc_816_;
goto v_reusejp_814_;
}
v_reusejp_814_:
{
return v___x_815_;
}
}
}
}
else
{
lean_dec_ref(v___x_787_);
goto v___jp_760_;
}
}
else
{
lean_object* v_a_818_; lean_object* v___x_820_; uint8_t v_isShared_821_; uint8_t v_isSharedCheck_825_; 
lean_dec_ref(v___x_787_);
lean_dec(v_b_743_);
lean_dec_ref(v_snd_739_);
lean_dec_ref(v_fst_738_);
lean_dec(v_fst_737_);
lean_dec_ref(v_fst_736_);
lean_dec(v_pi_735_);
v_a_818_ = lean_ctor_get(v___x_804_, 0);
v_isSharedCheck_825_ = !lean_is_exclusive(v___x_804_);
if (v_isSharedCheck_825_ == 0)
{
v___x_820_ = v___x_804_;
v_isShared_821_ = v_isSharedCheck_825_;
goto v_resetjp_819_;
}
else
{
lean_inc(v_a_818_);
lean_dec(v___x_804_);
v___x_820_ = lean_box(0);
v_isShared_821_ = v_isSharedCheck_825_;
goto v_resetjp_819_;
}
v_resetjp_819_:
{
lean_object* v___x_823_; 
if (v_isShared_821_ == 0)
{
v___x_823_ = v___x_820_;
goto v_reusejp_822_;
}
else
{
lean_object* v_reuseFailAlloc_824_; 
v_reuseFailAlloc_824_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_824_, 0, v_a_818_);
v___x_823_ = v_reuseFailAlloc_824_;
goto v_reusejp_822_;
}
v_reusejp_822_:
{
return v___x_823_;
}
}
}
}
}
else
{
lean_object* v___x_826_; lean_object* v___x_827_; lean_object* v___x_828_; 
v___x_826_ = ((lean_object*)(l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00main_spec__2_spec__2___redArg___closed__9));
v___x_827_ = lean_string_append(v___x_787_, v___x_826_);
v___x_828_ = lp_batteries_IO_println___at___00Batteries_Tactic_Lint_lintCore_spec__3(v___x_827_);
if (lean_obj_tag(v___x_828_) == 0)
{
lean_dec_ref_known(v___x_828_, 1);
goto v___jp_760_;
}
else
{
lean_object* v_a_829_; lean_object* v___x_831_; uint8_t v_isShared_832_; uint8_t v_isSharedCheck_836_; 
lean_dec(v_b_743_);
lean_dec_ref(v_snd_739_);
lean_dec_ref(v_fst_738_);
lean_dec(v_fst_737_);
lean_dec_ref(v_fst_736_);
lean_dec(v_pi_735_);
v_a_829_ = lean_ctor_get(v___x_828_, 0);
v_isSharedCheck_836_ = !lean_is_exclusive(v___x_828_);
if (v_isSharedCheck_836_ == 0)
{
v___x_831_ = v___x_828_;
v_isShared_832_ = v_isSharedCheck_836_;
goto v_resetjp_830_;
}
else
{
lean_inc(v_a_829_);
lean_dec(v___x_828_);
v___x_831_ = lean_box(0);
v_isShared_832_ = v_isSharedCheck_836_;
goto v_resetjp_830_;
}
v_resetjp_830_:
{
lean_object* v___x_834_; 
if (v_isShared_832_ == 0)
{
v___x_834_ = v___x_831_;
goto v_reusejp_833_;
}
else
{
lean_object* v_reuseFailAlloc_835_; 
v_reuseFailAlloc_835_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_835_, 0, v_a_829_);
v___x_834_ = v_reuseFailAlloc_835_;
goto v_reusejp_833_;
}
v_reusejp_833_:
{
return v___x_834_;
}
}
}
}
v___jp_760_:
{
lean_object* v___x_761_; lean_object* v_flush_762_; lean_object* v___x_763_; 
v___x_761_ = lean_get_stdout();
v_flush_762_ = lean_ctor_get(v___x_761_, 0);
lean_inc_ref(v_flush_762_);
lean_dec_ref(v___x_761_);
v___x_763_ = lean_apply_1(v_flush_762_, lean_box(0));
if (lean_obj_tag(v___x_763_) == 0)
{
lean_object* v___x_764_; lean_object* v___x_765_; 
lean_dec_ref_known(v___x_763_, 1);
v___x_764_ = lean_nat_add(v_b_743_, v___x_759_);
lean_dec(v_b_743_);
v___x_765_ = l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00main_spec__2_spec__2___redArg(v_pi_735_, v_mode_740_, v_fst_736_, v_fst_737_, v_fst_738_, v_snd_739_, v_tail_748_, v___x_764_);
return v___x_765_;
}
else
{
lean_object* v_a_766_; lean_object* v___x_768_; uint8_t v_isShared_769_; uint8_t v_isSharedCheck_773_; 
lean_dec(v_b_743_);
lean_dec_ref(v_snd_739_);
lean_dec_ref(v_fst_738_);
lean_dec(v_fst_737_);
lean_dec_ref(v_fst_736_);
lean_dec(v_pi_735_);
v_a_766_ = lean_ctor_get(v___x_763_, 0);
v_isSharedCheck_773_ = !lean_is_exclusive(v___x_763_);
if (v_isSharedCheck_773_ == 0)
{
v___x_768_ = v___x_763_;
v_isShared_769_ = v_isSharedCheck_773_;
goto v_resetjp_767_;
}
else
{
lean_inc(v_a_766_);
lean_dec(v___x_763_);
v___x_768_ = lean_box(0);
v_isShared_769_ = v_isSharedCheck_773_;
goto v_resetjp_767_;
}
v_resetjp_767_:
{
lean_object* v___x_771_; 
if (v_isShared_769_ == 0)
{
v___x_771_ = v___x_768_;
goto v_reusejp_770_;
}
else
{
lean_object* v_reuseFailAlloc_772_; 
v_reuseFailAlloc_772_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_772_, 0, v_a_766_);
v___x_771_ = v_reuseFailAlloc_772_;
goto v_reusejp_770_;
}
v_reusejp_770_:
{
return v___x_771_;
}
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00main_spec__2___redArg___boxed(lean_object* v_pi_837_, lean_object* v_fst_838_, lean_object* v_fst_839_, lean_object* v_fst_840_, lean_object* v_snd_841_, lean_object* v_mode_842_, lean_object* v_as_843_, lean_object* v_as_x27_844_, lean_object* v_b_845_, lean_object* v___y_846_){
_start:
{
lean_object* v_res_847_; 
v_res_847_ = l_List_forIn_x27_loop___at___00main_spec__2___redArg(v_pi_837_, v_fst_838_, v_fst_839_, v_fst_840_, v_snd_841_, v_mode_842_, v_as_843_, v_as_x27_844_, v_b_845_);
lean_dec(v_as_x27_844_);
lean_dec(v_as_843_);
lean_dec(v_mode_842_);
return v_res_847_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00main_spec__3___redArg(lean_object* v_fst_848_, lean_object* v_fst_849_, lean_object* v_a_850_, lean_object* v_snd_851_, lean_object* v_box_852_, lean_object* v_as_x27_853_, lean_object* v_b_854_){
_start:
{
if (lean_obj_tag(v_as_x27_853_) == 0)
{
lean_object* v___x_856_; 
lean_dec_ref(v_box_852_);
lean_dec_ref(v_snd_851_);
lean_dec(v_a_850_);
lean_dec_ref(v_fst_849_);
lean_dec(v_fst_848_);
v___x_856_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_856_, 0, v_b_854_);
return v___x_856_;
}
else
{
lean_object* v_head_857_; lean_object* v_snd_858_; lean_object* v_tail_859_; lean_object* v_fst_860_; lean_object* v_snd_861_; lean_object* v___x_863_; uint8_t v_isShared_864_; uint8_t v_isSharedCheck_889_; 
v_head_857_ = lean_ctor_get(v_as_x27_853_, 0);
v_snd_858_ = lean_ctor_get(v_head_857_, 1);
v_tail_859_ = lean_ctor_get(v_as_x27_853_, 1);
v_fst_860_ = lean_ctor_get(v_b_854_, 0);
v_snd_861_ = lean_ctor_get(v_b_854_, 1);
v_isSharedCheck_889_ = !lean_is_exclusive(v_b_854_);
if (v_isSharedCheck_889_ == 0)
{
v___x_863_ = v_b_854_;
v_isShared_864_ = v_isSharedCheck_889_;
goto v_resetjp_862_;
}
else
{
lean_inc(v_snd_861_);
lean_inc(v_fst_860_);
lean_dec(v_b_854_);
v___x_863_ = lean_box(0);
v_isShared_864_ = v_isSharedCheck_889_;
goto v_resetjp_862_;
}
v_resetjp_862_:
{
lean_object* v_fst_865_; lean_object* v_fst_866_; lean_object* v_snd_867_; lean_object* v___x_868_; lean_object* v___x_869_; lean_object* v___x_870_; lean_object* v___x_871_; uint8_t v___x_872_; uint8_t v___x_873_; lean_object* v___x_874_; 
v_fst_865_ = lean_ctor_get(v_head_857_, 0);
v_fst_866_ = lean_ctor_get(v_snd_858_, 0);
v_snd_867_ = lean_ctor_get(v_snd_858_, 1);
v___x_868_ = lean_obj_once(&l_List_forIn_x27_loop___at___00bestAt_spec__0___redArg___closed__0, &l_List_forIn_x27_loop___at___00bestAt_spec__0___redArg___closed__0_once, _init_l_List_forIn_x27_loop___at___00bestAt_spec__0___redArg___closed__0);
lean_inc(v_fst_848_);
v___x_869_ = lp_mathlib_Nat_cast___at___00Mathlib_Tactic_Linarith_SimplexAlgorithm_postprocess_spec__0(v_fst_848_);
v___x_870_ = l_Rat_div(v___x_868_, v___x_869_);
lean_inc_ref(v_snd_851_);
lean_inc(v_a_850_);
lean_inc_ref(v_fst_849_);
v___x_871_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_871_, 0, v_fst_849_);
lean_ctor_set(v___x_871_, 1, v___x_870_);
lean_ctor_set(v___x_871_, 2, v_a_850_);
lean_ctor_set(v___x_871_, 3, v_snd_851_);
v___x_872_ = lean_unbox(v_fst_865_);
v___x_873_ = lean_unbox(v_snd_867_);
lean_inc(v_fst_866_);
lean_inc_ref(v_box_852_);
v___x_874_ = lp_erdos883_Erdos883_Asym_Box_buildExplicit(v___x_871_, v_box_852_, v___x_872_, v_fst_866_, v___x_873_);
if (lean_obj_tag(v___x_874_) == 0)
{
lean_object* v___x_876_; 
if (v_isShared_864_ == 0)
{
v___x_876_ = v___x_863_;
goto v_reusejp_875_;
}
else
{
lean_object* v_reuseFailAlloc_878_; 
v_reuseFailAlloc_878_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_878_, 0, v_fst_860_);
lean_ctor_set(v_reuseFailAlloc_878_, 1, v_snd_861_);
v___x_876_ = v_reuseFailAlloc_878_;
goto v_reusejp_875_;
}
v_reusejp_875_:
{
v_as_x27_853_ = v_tail_859_;
v_b_854_ = v___x_876_;
goto _start;
}
}
else
{
lean_object* v_val_879_; lean_object* v_items_880_; lean_object* v___x_881_; lean_object* v___x_882_; lean_object* v___x_883_; lean_object* v___x_884_; lean_object* v___x_886_; 
v_val_879_ = lean_ctor_get(v___x_874_, 0);
lean_inc(v_val_879_);
lean_dec_ref_known(v___x_874_, 1);
v_items_880_ = lean_ctor_get(v_val_879_, 0);
lean_inc(v_items_880_);
lean_dec(v_val_879_);
v___x_881_ = lean_unsigned_to_nat(1u);
v___x_882_ = lean_nat_add(v_fst_860_, v___x_881_);
lean_dec(v_fst_860_);
v___x_883_ = l_List_lengthTR___redArg(v_items_880_);
lean_dec(v_items_880_);
v___x_884_ = lean_nat_add(v_snd_861_, v___x_883_);
lean_dec(v___x_883_);
lean_dec(v_snd_861_);
if (v_isShared_864_ == 0)
{
lean_ctor_set(v___x_863_, 1, v___x_884_);
lean_ctor_set(v___x_863_, 0, v___x_882_);
v___x_886_ = v___x_863_;
goto v_reusejp_885_;
}
else
{
lean_object* v_reuseFailAlloc_888_; 
v_reuseFailAlloc_888_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_888_, 0, v___x_882_);
lean_ctor_set(v_reuseFailAlloc_888_, 1, v___x_884_);
v___x_886_ = v_reuseFailAlloc_888_;
goto v_reusejp_885_;
}
v_reusejp_885_:
{
v_as_x27_853_ = v_tail_859_;
v_b_854_ = v___x_886_;
goto _start;
}
}
}
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00main_spec__3___redArg___boxed(lean_object* v_fst_890_, lean_object* v_fst_891_, lean_object* v_a_892_, lean_object* v_snd_893_, lean_object* v_box_894_, lean_object* v_as_x27_895_, lean_object* v_b_896_, lean_object* v___y_897_){
_start:
{
lean_object* v_res_898_; 
v_res_898_ = l_List_forIn_x27_loop___at___00main_spec__3___redArg(v_fst_890_, v_fst_891_, v_a_892_, v_snd_893_, v_box_894_, v_as_x27_895_, v_b_896_);
lean_dec(v_as_x27_895_);
return v_res_898_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00main_spec__4___redArg___lam__0(){
_start:
{
lean_object* v___x_900_; lean_object* v___x_901_; 
v___x_900_ = lean_io_mono_ms_now();
v___x_901_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_901_, 0, v___x_900_);
return v___x_901_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00main_spec__4___redArg___lam__0___boxed(lean_object* v___y_902_){
_start:
{
lean_object* v_res_903_; 
v_res_903_ = l_List_forIn_x27_loop___at___00main_spec__4___redArg___lam__0();
return v_res_903_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00main_spec__4___redArg(lean_object* v_fst_911_, lean_object* v_fst_912_, lean_object* v_snd_913_, lean_object* v_box_914_, lean_object* v_fst_915_, lean_object* v_as_x27_916_, lean_object* v_b_917_){
_start:
{
if (lean_obj_tag(v_as_x27_916_) == 0)
{
lean_object* v___x_919_; 
lean_dec_ref(v_fst_915_);
lean_dec_ref(v_box_914_);
lean_dec_ref(v_snd_913_);
lean_dec_ref(v_fst_912_);
lean_dec(v_fst_911_);
v___x_919_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_919_, 0, v_b_917_);
return v___x_919_;
}
else
{
lean_object* v_head_920_; lean_object* v_tail_921_; lean_object* v___x_922_; lean_object* v___x_923_; lean_object* v_a_924_; lean_object* v___x_925_; lean_object* v___x_926_; lean_object* v___x_927_; lean_object* v_a_928_; lean_object* v_fst_929_; lean_object* v_snd_930_; lean_object* v___x_931_; lean_object* v_a_932_; lean_object* v___x_933_; lean_object* v_snd_934_; lean_object* v_fst_935_; lean_object* v_snd_936_; lean_object* v___x_937_; lean_object* v___x_938_; lean_object* v___x_939_; lean_object* v___x_940_; lean_object* v___x_941_; lean_object* v___x_942_; lean_object* v___x_943_; lean_object* v___x_944_; lean_object* v___x_945_; lean_object* v___x_946_; lean_object* v___x_947_; lean_object* v___x_948_; lean_object* v___x_949_; lean_object* v___x_950_; lean_object* v___x_951_; lean_object* v___x_952_; lean_object* v___x_953_; lean_object* v___x_954_; lean_object* v___x_955_; lean_object* v___x_956_; lean_object* v___x_957_; lean_object* v___x_958_; lean_object* v___x_959_; lean_object* v___x_960_; lean_object* v___x_961_; lean_object* v___x_962_; lean_object* v___x_963_; lean_object* v___x_964_; lean_object* v___x_965_; lean_object* v___x_966_; lean_object* v___x_967_; 
v_head_920_ = lean_ctor_get(v_as_x27_916_, 0);
v_tail_921_ = lean_ctor_get(v_as_x27_916_, 1);
v___x_922_ = lean_box(0);
v___x_923_ = l_List_forIn_x27_loop___at___00main_spec__4___redArg___lam__0();
v_a_924_ = lean_ctor_get(v___x_923_, 0);
lean_inc(v_a_924_);
lean_dec_ref(v___x_923_);
v___x_925_ = lp_erdos883_Erdos883_Asym_Box_options;
v___x_926_ = ((lean_object*)(l_List_forIn_x27_loop___at___00main_spec__4___redArg___closed__0));
lean_inc_ref_n(v_box_914_, 2);
lean_inc_ref_n(v_snd_913_, 2);
lean_inc_n(v_head_920_, 3);
lean_inc_ref_n(v_fst_912_, 2);
lean_inc_n(v_fst_911_, 3);
v___x_927_ = l_List_forIn_x27_loop___at___00main_spec__3___redArg(v_fst_911_, v_fst_912_, v_head_920_, v_snd_913_, v_box_914_, v___x_925_, v___x_926_);
v_a_928_ = lean_ctor_get(v___x_927_, 0);
lean_inc(v_a_928_);
lean_dec_ref(v___x_927_);
v_fst_929_ = lean_ctor_get(v_a_928_, 0);
lean_inc(v_fst_929_);
v_snd_930_ = lean_ctor_get(v_a_928_, 1);
lean_inc(v_snd_930_);
lean_dec(v_a_928_);
v___x_931_ = l_List_forIn_x27_loop___at___00main_spec__4___redArg___lam__0();
v_a_932_ = lean_ctor_get(v___x_931_, 0);
lean_inc(v_a_932_);
lean_dec_ref(v___x_931_);
lean_inc_ref(v_fst_915_);
v___x_933_ = l_bestAt(v_fst_912_, v_fst_911_, v_fst_915_, v_snd_913_, v_head_920_, v_box_914_);
v_snd_934_ = lean_ctor_get(v___x_933_, 1);
lean_inc(v_snd_934_);
lean_dec_ref(v___x_933_);
v_fst_935_ = lean_ctor_get(v_snd_934_, 0);
lean_inc(v_fst_935_);
v_snd_936_ = lean_ctor_get(v_snd_934_, 1);
lean_inc(v_snd_936_);
lean_dec(v_snd_934_);
v___x_937_ = lean_io_mono_ms_now();
v___x_938_ = ((lean_object*)(l_List_forIn_x27_loop___at___00main_spec__4___redArg___closed__1));
v___x_939_ = l_Nat_reprFast(v_head_920_);
v___x_940_ = lean_string_append(v___x_938_, v___x_939_);
lean_dec_ref(v___x_939_);
v___x_941_ = ((lean_object*)(l_List_forIn_x27_loop___at___00main_spec__1___redArg___closed__1));
v___x_942_ = lean_string_append(v___x_940_, v___x_941_);
v___x_943_ = l_Nat_reprFast(v_fst_929_);
v___x_944_ = lean_string_append(v___x_942_, v___x_943_);
lean_dec_ref(v___x_943_);
v___x_945_ = ((lean_object*)(l_List_forIn_x27_loop___at___00main_spec__4___redArg___closed__2));
v___x_946_ = lean_string_append(v___x_944_, v___x_945_);
v___x_947_ = l_Nat_reprFast(v_snd_930_);
v___x_948_ = lean_string_append(v___x_946_, v___x_947_);
lean_dec_ref(v___x_947_);
v___x_949_ = ((lean_object*)(l_List_forIn_x27_loop___at___00main_spec__4___redArg___closed__3));
v___x_950_ = lean_string_append(v___x_948_, v___x_949_);
v___x_951_ = lean_nat_sub(v_a_932_, v_a_924_);
lean_dec(v_a_924_);
v___x_952_ = l_Nat_reprFast(v___x_951_);
v___x_953_ = lean_string_append(v___x_950_, v___x_952_);
lean_dec_ref(v___x_952_);
v___x_954_ = ((lean_object*)(l_List_forIn_x27_loop___at___00main_spec__4___redArg___closed__4));
v___x_955_ = lean_string_append(v___x_953_, v___x_954_);
v___x_956_ = lean_nat_sub(v___x_937_, v_a_932_);
lean_dec(v_a_932_);
lean_dec(v___x_937_);
v___x_957_ = l_Nat_reprFast(v___x_956_);
v___x_958_ = lean_string_append(v___x_955_, v___x_957_);
lean_dec_ref(v___x_957_);
v___x_959_ = ((lean_object*)(l_List_forIn_x27_loop___at___00main_spec__4___redArg___closed__5));
v___x_960_ = lean_string_append(v___x_958_, v___x_959_);
v___x_961_ = l_Nat_reprFast(v_fst_935_);
v___x_962_ = lean_string_append(v___x_960_, v___x_961_);
lean_dec_ref(v___x_961_);
v___x_963_ = ((lean_object*)(l_fmtBest___closed__1));
v___x_964_ = lean_string_append(v___x_962_, v___x_963_);
v___x_965_ = l_fmtBest(v_fst_911_, v_snd_936_);
v___x_966_ = lean_string_append(v___x_964_, v___x_965_);
lean_dec_ref(v___x_965_);
v___x_967_ = lp_batteries_IO_println___at___00Batteries_Tactic_Lint_lintCore_spec__3(v___x_966_);
if (lean_obj_tag(v___x_967_) == 0)
{
lean_dec_ref_known(v___x_967_, 1);
v_as_x27_916_ = v_tail_921_;
v_b_917_ = v___x_922_;
goto _start;
}
else
{
lean_dec_ref(v_fst_915_);
lean_dec_ref(v_box_914_);
lean_dec_ref(v_snd_913_);
lean_dec_ref(v_fst_912_);
lean_dec(v_fst_911_);
return v___x_967_;
}
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00main_spec__4___redArg___boxed(lean_object* v_fst_969_, lean_object* v_fst_970_, lean_object* v_snd_971_, lean_object* v_box_972_, lean_object* v_fst_973_, lean_object* v_as_x27_974_, lean_object* v_b_975_, lean_object* v___y_976_){
_start:
{
lean_object* v_res_977_; 
v_res_977_ = l_List_forIn_x27_loop___at___00main_spec__4___redArg(v_fst_969_, v_fst_970_, v_snd_971_, v_box_972_, v_fst_973_, v_as_x27_974_, v_b_975_);
lean_dec(v_as_x27_974_);
return v_res_977_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00main_spec__6___redArg(lean_object* v_fst_979_, lean_object* v_fst_980_, lean_object* v_fst_981_, lean_object* v_snd_982_, lean_object* v___x_983_, lean_object* v___x_984_, lean_object* v___x_985_, lean_object* v_as_x27_986_, uint8_t v_b_987_){
_start:
{
if (lean_obj_tag(v_as_x27_986_) == 0)
{
lean_object* v___x_989_; lean_object* v___x_990_; 
lean_dec_ref(v___x_984_);
lean_dec_ref(v___x_983_);
lean_dec_ref(v_snd_982_);
lean_dec_ref(v_fst_981_);
lean_dec(v_fst_980_);
lean_dec_ref(v_fst_979_);
v___x_989_ = lean_box(v_b_987_);
v___x_990_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_990_, 0, v___x_989_);
return v___x_990_;
}
else
{
if (v_b_987_ == 0)
{
lean_object* v_head_991_; lean_object* v_tail_992_; lean_object* v___x_993_; lean_object* v_snd_994_; lean_object* v_fst_995_; lean_object* v_fst_996_; lean_object* v_snd_997_; lean_object* v_nb_998_; uint8_t v_done_999_; 
v_head_991_ = lean_ctor_get(v_as_x27_986_, 0);
v_tail_992_ = lean_ctor_get(v_as_x27_986_, 1);
lean_inc_ref(v___x_983_);
lean_inc(v_head_991_);
lean_inc_ref(v_snd_982_);
lean_inc_ref(v_fst_981_);
lean_inc(v_fst_980_);
lean_inc_ref(v_fst_979_);
v___x_993_ = l_bestAt(v_fst_979_, v_fst_980_, v_fst_981_, v_snd_982_, v_head_991_, v___x_983_);
v_snd_994_ = lean_ctor_get(v___x_993_, 1);
lean_inc(v_snd_994_);
v_fst_995_ = lean_ctor_get(v___x_993_, 0);
lean_inc(v_fst_995_);
lean_dec_ref(v___x_993_);
v_fst_996_ = lean_ctor_get(v_snd_994_, 0);
lean_inc(v_fst_996_);
v_snd_997_ = lean_ctor_get(v_snd_994_, 1);
lean_inc(v_snd_997_);
lean_dec(v_snd_994_);
v_nb_998_ = lean_unsigned_to_nat(0u);
v_done_999_ = lean_nat_dec_lt(v_nb_998_, v_fst_996_);
if (v_done_999_ == 0)
{
lean_dec(v_snd_997_);
lean_dec(v_fst_996_);
lean_dec(v_fst_995_);
v_as_x27_986_ = v_tail_992_;
goto _start;
}
else
{
lean_object* v___x_1001_; lean_object* v___x_1002_; lean_object* v___x_1003_; lean_object* v___x_1004_; lean_object* v___x_1005_; lean_object* v___x_1006_; lean_object* v___x_1007_; lean_object* v___x_1008_; lean_object* v___x_1009_; lean_object* v___x_1010_; lean_object* v___x_1011_; lean_object* v___x_1012_; lean_object* v___x_1013_; lean_object* v___x_1014_; lean_object* v___x_1015_; lean_object* v___x_1016_; lean_object* v___x_1017_; lean_object* v___x_1018_; lean_object* v___x_1019_; lean_object* v___x_1020_; lean_object* v___x_1021_; lean_object* v___x_1022_; lean_object* v___x_1023_; 
v___x_1001_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__8___closed__1));
v___x_1002_ = ((lean_object*)(l_List_forIn_x27_loop___at___00main_spec__6___redArg___closed__0));
lean_inc_ref(v___x_984_);
v___x_1003_ = lean_string_append(v___x_984_, v___x_1002_);
lean_inc(v_head_991_);
v___x_1004_ = l_Nat_reprFast(v_head_991_);
v___x_1005_ = lean_string_append(v___x_1003_, v___x_1004_);
lean_dec_ref(v___x_1004_);
v___x_1006_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__8___closed__13));
v___x_1007_ = lean_string_append(v___x_1005_, v___x_1006_);
lean_inc(v_fst_980_);
v___x_1008_ = l_fmtBest(v_fst_980_, v_snd_997_);
v___x_1009_ = lean_string_append(v___x_1007_, v___x_1008_);
lean_dec_ref(v___x_1008_);
v___x_1010_ = ((lean_object*)(l_List_forIn_x27_loop___at___00main_spec__1___redArg___closed__1));
v___x_1011_ = lean_string_append(v___x_1009_, v___x_1010_);
v___x_1012_ = l_Nat_reprFast(v_fst_995_);
v___x_1013_ = lean_string_append(v___x_1011_, v___x_1012_);
lean_dec_ref(v___x_1012_);
v___x_1014_ = ((lean_object*)(l_List_forIn_x27_loop___at___00main_spec__1___redArg___closed__2));
v___x_1015_ = lean_string_append(v___x_1013_, v___x_1014_);
v___x_1016_ = l_Nat_reprFast(v_fst_996_);
v___x_1017_ = lean_string_append(v___x_1015_, v___x_1016_);
lean_dec_ref(v___x_1016_);
v___x_1018_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__8___closed__6));
v___x_1019_ = lean_string_append(v___x_1017_, v___x_1018_);
v___x_1020_ = lean_unsigned_to_nat(5u);
v___x_1021_ = lean_array_get_borrowed(v___x_1001_, v___x_985_, v___x_1020_);
v___x_1022_ = lean_string_append(v___x_1019_, v___x_1021_);
v___x_1023_ = lp_batteries_IO_println___at___00Batteries_Tactic_Lint_lintCore_spec__3(v___x_1022_);
if (lean_obj_tag(v___x_1023_) == 0)
{
lean_dec_ref_known(v___x_1023_, 1);
v_as_x27_986_ = v_tail_992_;
v_b_987_ = v_done_999_;
goto _start;
}
else
{
lean_object* v_a_1025_; lean_object* v___x_1027_; uint8_t v_isShared_1028_; uint8_t v_isSharedCheck_1032_; 
lean_dec_ref(v___x_984_);
lean_dec_ref(v___x_983_);
lean_dec_ref(v_snd_982_);
lean_dec_ref(v_fst_981_);
lean_dec(v_fst_980_);
lean_dec_ref(v_fst_979_);
v_a_1025_ = lean_ctor_get(v___x_1023_, 0);
v_isSharedCheck_1032_ = !lean_is_exclusive(v___x_1023_);
if (v_isSharedCheck_1032_ == 0)
{
v___x_1027_ = v___x_1023_;
v_isShared_1028_ = v_isSharedCheck_1032_;
goto v_resetjp_1026_;
}
else
{
lean_inc(v_a_1025_);
lean_dec(v___x_1023_);
v___x_1027_ = lean_box(0);
v_isShared_1028_ = v_isSharedCheck_1032_;
goto v_resetjp_1026_;
}
v_resetjp_1026_:
{
lean_object* v___x_1030_; 
if (v_isShared_1028_ == 0)
{
v___x_1030_ = v___x_1027_;
goto v_reusejp_1029_;
}
else
{
lean_object* v_reuseFailAlloc_1031_; 
v_reuseFailAlloc_1031_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1031_, 0, v_a_1025_);
v___x_1030_ = v_reuseFailAlloc_1031_;
goto v_reusejp_1029_;
}
v_reusejp_1029_:
{
return v___x_1030_;
}
}
}
}
}
else
{
lean_object* v_tail_1033_; 
v_tail_1033_ = lean_ctor_get(v_as_x27_986_, 1);
v_as_x27_986_ = v_tail_1033_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00main_spec__6___redArg___boxed(lean_object* v_fst_1035_, lean_object* v_fst_1036_, lean_object* v_fst_1037_, lean_object* v_snd_1038_, lean_object* v___x_1039_, lean_object* v___x_1040_, lean_object* v___x_1041_, lean_object* v_as_x27_1042_, lean_object* v_b_1043_, lean_object* v___y_1044_){
_start:
{
uint8_t v_b_boxed_1045_; lean_object* v_res_1046_; 
v_b_boxed_1045_ = lean_unbox(v_b_1043_);
v_res_1046_ = l_List_forIn_x27_loop___at___00main_spec__6___redArg(v_fst_1035_, v_fst_1036_, v_fst_1037_, v_snd_1038_, v___x_1039_, v___x_1040_, v___x_1041_, v_as_x27_1042_, v_b_boxed_1045_);
lean_dec(v_as_x27_1042_);
lean_dec_ref(v___x_1041_);
return v_res_1046_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00main_spec__5___redArg(lean_object* v_fst_1048_, lean_object* v_fst_1049_, lean_object* v_snd_1050_, lean_object* v___x_1051_, uint8_t v___y_1052_, lean_object* v___x_1053_, lean_object* v___x_1054_, lean_object* v_fst_1055_, lean_object* v___x_1056_, lean_object* v___x_1057_, lean_object* v___x_1058_, lean_object* v_as_x27_1059_, uint8_t v_b_1060_){
_start:
{
if (lean_obj_tag(v_as_x27_1059_) == 0)
{
lean_object* v___x_1062_; lean_object* v___x_1063_; 
lean_dec_ref(v___x_1057_);
lean_dec_ref(v___x_1056_);
lean_dec_ref(v_fst_1055_);
lean_dec(v___x_1053_);
lean_dec_ref(v___x_1051_);
lean_dec_ref(v_snd_1050_);
lean_dec_ref(v_fst_1049_);
lean_dec(v_fst_1048_);
v___x_1062_ = lean_box(v_b_1060_);
v___x_1063_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1063_, 0, v___x_1062_);
return v___x_1063_;
}
else
{
if (v_b_1060_ == 0)
{
lean_object* v_head_1064_; lean_object* v_tail_1065_; lean_object* v___x_1066_; uint8_t v___x_1067_; lean_object* v___x_1068_; lean_object* v___x_1069_; lean_object* v___x_1070_; lean_object* v___x_1071_; lean_object* v___x_1072_; 
v_head_1064_ = lean_ctor_get(v_as_x27_1059_, 0);
v_tail_1065_ = lean_ctor_get(v_as_x27_1059_, 1);
v___x_1066_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__8___closed__11));
v___x_1067_ = lean_string_dec_eq(v___x_1054_, v___x_1066_);
v___x_1068_ = lean_obj_once(&l_List_forIn_x27_loop___at___00bestAt_spec__0___redArg___closed__0, &l_List_forIn_x27_loop___at___00bestAt_spec__0___redArg___closed__0_once, _init_l_List_forIn_x27_loop___at___00bestAt_spec__0___redArg___closed__0);
lean_inc(v_fst_1048_);
v___x_1069_ = lp_mathlib_Nat_cast___at___00Mathlib_Tactic_Linarith_SimplexAlgorithm_postprocess_spec__0(v_fst_1048_);
v___x_1070_ = l_Rat_div(v___x_1068_, v___x_1069_);
lean_inc_ref(v_snd_1050_);
lean_inc(v_head_1064_);
lean_inc_ref(v___x_1070_);
lean_inc_ref(v_fst_1049_);
v___x_1071_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_1071_, 0, v_fst_1049_);
lean_ctor_set(v___x_1071_, 1, v___x_1070_);
lean_ctor_set(v___x_1071_, 2, v_head_1064_);
lean_ctor_set(v___x_1071_, 3, v_snd_1050_);
lean_inc(v___x_1053_);
lean_inc_ref(v___x_1051_);
v___x_1072_ = lp_erdos883_Erdos883_Asym_Box_buildExplicit(v___x_1071_, v___x_1051_, v___y_1052_, v___x_1053_, v___x_1067_);
if (lean_obj_tag(v___x_1072_) == 0)
{
lean_dec_ref(v___x_1070_);
v_as_x27_1059_ = v_tail_1065_;
goto _start;
}
else
{
lean_object* v_val_1074_; lean_object* v___x_1076_; uint8_t v_isShared_1077_; uint8_t v_isSharedCheck_1110_; 
v_val_1074_ = lean_ctor_get(v___x_1072_, 0);
v_isSharedCheck_1110_ = !lean_is_exclusive(v___x_1072_);
if (v_isSharedCheck_1110_ == 0)
{
v___x_1076_ = v___x_1072_;
v_isShared_1077_ = v_isSharedCheck_1110_;
goto v_resetjp_1075_;
}
else
{
lean_inc(v_val_1074_);
lean_dec(v___x_1072_);
v___x_1076_ = lean_box(0);
v_isShared_1077_ = v_isSharedCheck_1110_;
goto v_resetjp_1075_;
}
v_resetjp_1075_:
{
lean_object* v___x_1078_; lean_object* v___x_1079_; uint8_t v_done_1080_; 
lean_inc_ref(v_fst_1055_);
lean_inc_ref(v_fst_1049_);
v___x_1078_ = lp_erdos883_Erdos883_Asym_Box_slackPv(v_fst_1049_, v_val_1074_, v___x_1070_, v_fst_1055_);
v___x_1079_ = lean_obj_once(&l_List_forIn_x27_loop___at___00bestAt_spec__0___redArg___closed__1, &l_List_forIn_x27_loop___at___00bestAt_spec__0___redArg___closed__1_once, _init_l_List_forIn_x27_loop___at___00bestAt_spec__0___redArg___closed__1);
lean_inc_ref(v___x_1078_);
v_done_1080_ = l_Rat_instDecidableLe(v___x_1079_, v___x_1078_);
if (v_done_1080_ == 0)
{
lean_dec_ref(v___x_1078_);
lean_del_object(v___x_1076_);
v_as_x27_1059_ = v_tail_1065_;
goto _start;
}
else
{
lean_object* v___x_1082_; lean_object* v___x_1083_; lean_object* v___x_1084_; lean_object* v___x_1085_; lean_object* v___x_1086_; lean_object* v___x_1087_; lean_object* v___x_1088_; lean_object* v___x_1089_; lean_object* v___x_1091_; 
v___x_1082_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__8___closed__1));
v___x_1083_ = ((lean_object*)(l_List_forIn_x27_loop___at___00main_spec__5___redArg___closed__0));
lean_inc_ref(v___x_1056_);
v___x_1084_ = lean_string_append(v___x_1056_, v___x_1083_);
lean_inc(v_head_1064_);
v___x_1085_ = l_Nat_reprFast(v_head_1064_);
v___x_1086_ = lean_string_append(v___x_1084_, v___x_1085_);
lean_dec_ref(v___x_1085_);
v___x_1087_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__8___closed__13));
v___x_1088_ = lean_string_append(v___x_1086_, v___x_1087_);
lean_inc_ref(v___x_1057_);
v___x_1089_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1089_, 0, v___x_1057_);
lean_ctor_set(v___x_1089_, 1, v___x_1078_);
if (v_isShared_1077_ == 0)
{
lean_ctor_set(v___x_1076_, 0, v___x_1089_);
v___x_1091_ = v___x_1076_;
goto v_reusejp_1090_;
}
else
{
lean_object* v_reuseFailAlloc_1109_; 
v_reuseFailAlloc_1109_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1109_, 0, v___x_1089_);
v___x_1091_ = v_reuseFailAlloc_1109_;
goto v_reusejp_1090_;
}
v_reusejp_1090_:
{
lean_object* v___x_1092_; lean_object* v___x_1093_; lean_object* v___x_1094_; lean_object* v___x_1095_; lean_object* v___x_1096_; lean_object* v___x_1097_; lean_object* v___x_1098_; lean_object* v___x_1099_; 
lean_inc(v_fst_1048_);
v___x_1092_ = l_fmtBest(v_fst_1048_, v___x_1091_);
v___x_1093_ = lean_string_append(v___x_1088_, v___x_1092_);
lean_dec_ref(v___x_1092_);
v___x_1094_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__8___closed__6));
v___x_1095_ = lean_string_append(v___x_1093_, v___x_1094_);
v___x_1096_ = lean_unsigned_to_nat(5u);
v___x_1097_ = lean_array_get_borrowed(v___x_1082_, v___x_1058_, v___x_1096_);
v___x_1098_ = lean_string_append(v___x_1095_, v___x_1097_);
v___x_1099_ = lp_batteries_IO_println___at___00Batteries_Tactic_Lint_lintCore_spec__3(v___x_1098_);
if (lean_obj_tag(v___x_1099_) == 0)
{
lean_dec_ref_known(v___x_1099_, 1);
v_as_x27_1059_ = v_tail_1065_;
v_b_1060_ = v_done_1080_;
goto _start;
}
else
{
lean_object* v_a_1101_; lean_object* v___x_1103_; uint8_t v_isShared_1104_; uint8_t v_isSharedCheck_1108_; 
lean_dec_ref(v___x_1057_);
lean_dec_ref(v___x_1056_);
lean_dec_ref(v_fst_1055_);
lean_dec(v___x_1053_);
lean_dec_ref(v___x_1051_);
lean_dec_ref(v_snd_1050_);
lean_dec_ref(v_fst_1049_);
lean_dec(v_fst_1048_);
v_a_1101_ = lean_ctor_get(v___x_1099_, 0);
v_isSharedCheck_1108_ = !lean_is_exclusive(v___x_1099_);
if (v_isSharedCheck_1108_ == 0)
{
v___x_1103_ = v___x_1099_;
v_isShared_1104_ = v_isSharedCheck_1108_;
goto v_resetjp_1102_;
}
else
{
lean_inc(v_a_1101_);
lean_dec(v___x_1099_);
v___x_1103_ = lean_box(0);
v_isShared_1104_ = v_isSharedCheck_1108_;
goto v_resetjp_1102_;
}
v_resetjp_1102_:
{
lean_object* v___x_1106_; 
if (v_isShared_1104_ == 0)
{
v___x_1106_ = v___x_1103_;
goto v_reusejp_1105_;
}
else
{
lean_object* v_reuseFailAlloc_1107_; 
v_reuseFailAlloc_1107_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1107_, 0, v_a_1101_);
v___x_1106_ = v_reuseFailAlloc_1107_;
goto v_reusejp_1105_;
}
v_reusejp_1105_:
{
return v___x_1106_;
}
}
}
}
}
}
}
}
else
{
lean_object* v_tail_1111_; 
v_tail_1111_ = lean_ctor_get(v_as_x27_1059_, 1);
v_as_x27_1059_ = v_tail_1111_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00main_spec__5___redArg___boxed(lean_object* v_fst_1113_, lean_object* v_fst_1114_, lean_object* v_snd_1115_, lean_object* v___x_1116_, lean_object* v___y_1117_, lean_object* v___x_1118_, lean_object* v___x_1119_, lean_object* v_fst_1120_, lean_object* v___x_1121_, lean_object* v___x_1122_, lean_object* v___x_1123_, lean_object* v_as_x27_1124_, lean_object* v_b_1125_, lean_object* v___y_1126_){
_start:
{
uint8_t v___y_16729__boxed_1127_; uint8_t v_b_boxed_1128_; lean_object* v_res_1129_; 
v___y_16729__boxed_1127_ = lean_unbox(v___y_1117_);
v_b_boxed_1128_ = lean_unbox(v_b_1125_);
v_res_1129_ = l_List_forIn_x27_loop___at___00main_spec__5___redArg(v_fst_1113_, v_fst_1114_, v_snd_1115_, v___x_1116_, v___y_16729__boxed_1127_, v___x_1118_, v___x_1119_, v_fst_1120_, v___x_1121_, v___x_1122_, v___x_1123_, v_as_x27_1124_, v_b_boxed_1128_);
lean_dec(v_as_x27_1124_);
lean_dec_ref(v___x_1123_);
lean_dec_ref(v___x_1119_);
return v_res_1129_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__7_spec__8(lean_object* v___x_1143_, lean_object* v___x_1144_, lean_object* v_pi_1145_, lean_object* v_fst_1146_, lean_object* v_fst_1147_, lean_object* v_snd_1148_, lean_object* v_fst_1149_, lean_object* v_as_1150_, size_t v_sz_1151_, size_t v_i_1152_, lean_object* v_b_1153_){
_start:
{
lean_object* v_a_1156_; uint8_t v___x_1160_; 
v___x_1160_ = lean_usize_dec_lt(v_i_1152_, v_sz_1151_);
if (v___x_1160_ == 0)
{
lean_object* v___x_1161_; 
lean_dec_ref(v_fst_1149_);
lean_dec_ref(v_snd_1148_);
lean_dec_ref(v_fst_1147_);
lean_dec(v_fst_1146_);
lean_dec(v_pi_1145_);
v___x_1161_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1161_, 0, v_b_1153_);
return v___x_1161_;
}
else
{
lean_object* v___x_1162_; lean_object* v___x_1167_; lean_object* v_nb_1168_; lean_object* v_a_1169_; lean_object* v___x_1170_; lean_object* v___x_1171_; lean_object* v___x_1172_; lean_object* v___x_1173_; lean_object* v___x_1174_; lean_object* v___x_1175_; lean_object* v___x_1176_; lean_object* v___x_1177_; uint8_t v___x_1178_; 
v___x_1162_ = lean_box(0);
v___x_1167_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__8___closed__1));
v_nb_1168_ = lean_unsigned_to_nat(0u);
v_a_1169_ = lean_array_uget_borrowed(v_as_1150_, v_i_1152_);
v___x_1170_ = ((lean_object*)(l_fmtBest___closed__1));
v___x_1171_ = lean_box(0);
v___x_1172_ = l_String_splitOnAux(v_a_1169_, v___x_1170_, v_nb_1168_, v_nb_1168_, v_nb_1168_, v___x_1171_);
v___x_1173_ = lean_array_mk(v___x_1172_);
v___x_1174_ = lean_array_get_borrowed(v___x_1167_, v___x_1173_, v_nb_1168_);
v___x_1175_ = lean_string_utf8_byte_size(v___x_1174_);
lean_inc(v___x_1174_);
v___x_1176_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1176_, 0, v___x_1174_);
lean_ctor_set(v___x_1176_, 1, v_nb_1168_);
lean_ctor_set(v___x_1176_, 2, v___x_1175_);
v___x_1177_ = l_String_Slice_toNat_x21(v___x_1176_);
lean_dec_ref_known(v___x_1176_, 3);
v___x_1178_ = lean_nat_dec_le(v___x_1143_, v___x_1177_);
if (v___x_1178_ == 0)
{
lean_dec(v___x_1177_);
lean_dec_ref(v___x_1173_);
v_a_1156_ = v___x_1162_;
goto v___jp_1155_;
}
else
{
uint8_t v___x_1179_; 
v___x_1179_ = lean_nat_dec_lt(v___x_1177_, v___x_1144_);
if (v___x_1179_ == 0)
{
lean_dec(v___x_1177_);
lean_dec_ref(v___x_1173_);
v_a_1156_ = v___x_1162_;
goto v___jp_1155_;
}
else
{
lean_object* v___x_1180_; lean_object* v___x_1181_; lean_object* v___x_1182_; lean_object* v_snd_1183_; lean_object* v_fst_1184_; lean_object* v_fst_1185_; lean_object* v_snd_1186_; lean_object* v___x_1187_; lean_object* v___x_1188_; lean_object* v_num_1189_; lean_object* v___x_1190_; lean_object* v_num_1191_; lean_object* v___x_1193_; uint8_t v_isShared_1194_; uint8_t v_isSharedCheck_1278_; 
v___x_1180_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__8___closed__2, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__8___closed__2_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__8___closed__2);
v___x_1181_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__8___closed__3, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__8___closed__3_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__8___closed__3);
v___x_1182_ = lean_array_get_borrowed(v___x_1180_, v___x_1181_, v___x_1177_);
v_snd_1183_ = lean_ctor_get(v___x_1182_, 1);
v_fst_1184_ = lean_ctor_get(v___x_1182_, 0);
v_fst_1185_ = lean_ctor_get(v_snd_1183_, 0);
v_snd_1186_ = lean_ctor_get(v_snd_1183_, 1);
v___x_1187_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__8___closed__4, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__8___closed__4_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__8___closed__4);
v___x_1188_ = l_Rat_mul(v_fst_1184_, v___x_1187_);
v_num_1189_ = lean_ctor_get(v___x_1188_, 0);
lean_inc(v_num_1189_);
lean_dec_ref(v___x_1188_);
v___x_1190_ = l_Rat_mul(v_fst_1185_, v___x_1187_);
v_num_1191_ = lean_ctor_get(v___x_1190_, 0);
v_isSharedCheck_1278_ = !lean_is_exclusive(v___x_1190_);
if (v_isSharedCheck_1278_ == 0)
{
lean_object* v_unused_1279_; 
v_unused_1279_ = lean_ctor_get(v___x_1190_, 1);
lean_dec(v_unused_1279_);
v___x_1193_ = v___x_1190_;
v_isShared_1194_ = v_isSharedCheck_1278_;
goto v_resetjp_1192_;
}
else
{
lean_inc(v_num_1191_);
lean_dec(v___x_1190_);
v___x_1193_ = lean_box(0);
v_isShared_1194_ = v_isSharedCheck_1278_;
goto v_resetjp_1192_;
}
v_resetjp_1192_:
{
lean_object* v___x_1195_; lean_object* v_num_1196_; lean_object* v___x_1198_; uint8_t v_isShared_1199_; uint8_t v_isSharedCheck_1276_; 
v___x_1195_ = l_Rat_mul(v_snd_1186_, v___x_1187_);
v_num_1196_ = lean_ctor_get(v___x_1195_, 0);
v_isSharedCheck_1276_ = !lean_is_exclusive(v___x_1195_);
if (v_isSharedCheck_1276_ == 0)
{
lean_object* v_unused_1277_; 
v_unused_1277_ = lean_ctor_get(v___x_1195_, 1);
lean_dec(v_unused_1277_);
v___x_1198_ = v___x_1195_;
v_isShared_1199_ = v_isSharedCheck_1276_;
goto v_resetjp_1197_;
}
else
{
lean_inc(v_num_1196_);
lean_dec(v___x_1195_);
v___x_1198_ = lean_box(0);
v_isShared_1199_ = v_isSharedCheck_1276_;
goto v_resetjp_1197_;
}
v_resetjp_1197_:
{
lean_object* v___x_1200_; lean_object* v___x_1201_; lean_object* v___x_1202_; lean_object* v___x_1203_; lean_object* v___x_1204_; lean_object* v___x_1205_; lean_object* v___x_1206_; lean_object* v___x_1207_; lean_object* v___x_1208_; lean_object* v___x_1209_; lean_object* v___x_1210_; lean_object* v___x_1211_; lean_object* v___x_1212_; uint8_t v___x_1213_; 
lean_inc(v_pi_1145_);
v___x_1200_ = l_Nat_reprFast(v_pi_1145_);
v___x_1201_ = lean_string_append(v___x_1200_, v___x_1170_);
v___x_1202_ = l_Nat_reprFast(v___x_1177_);
v___x_1203_ = lean_string_append(v___x_1201_, v___x_1202_);
lean_dec_ref(v___x_1202_);
v___x_1204_ = lean_string_append(v___x_1203_, v___x_1170_);
v___x_1205_ = l_Int_repr(v_num_1189_);
lean_dec(v_num_1189_);
v___x_1206_ = lean_string_append(v___x_1204_, v___x_1205_);
lean_dec_ref(v___x_1205_);
v___x_1207_ = lean_string_append(v___x_1206_, v___x_1170_);
v___x_1208_ = l_Int_repr(v_num_1191_);
lean_dec(v_num_1191_);
v___x_1209_ = lean_string_append(v___x_1207_, v___x_1208_);
lean_dec_ref(v___x_1208_);
v___x_1210_ = lean_string_append(v___x_1209_, v___x_1170_);
v___x_1211_ = l_Int_repr(v_num_1196_);
lean_dec(v_num_1196_);
v___x_1212_ = lean_string_append(v___x_1210_, v___x_1211_);
lean_dec_ref(v___x_1211_);
lean_inc(v___x_1182_);
v___x_1213_ = lp_erdos883_Erdos883_Asym_Box_isStrip(v___x_1182_);
if (v___x_1213_ == 0)
{
lean_object* v___x_1214_; lean_object* v___x_1215_; uint8_t v___y_1217_; lean_object* v___x_1264_; lean_object* v___x_1265_; lean_object* v___x_1266_; uint8_t v___x_1267_; 
v___x_1214_ = lean_unsigned_to_nat(3u);
v___x_1215_ = lean_unsigned_to_nat(4u);
v___x_1264_ = lean_unsigned_to_nat(2u);
v___x_1265_ = lean_array_get_borrowed(v___x_1167_, v___x_1173_, v___x_1264_);
v___x_1266_ = ((lean_object*)(l_kindStr___closed__0));
v___x_1267_ = lean_string_dec_eq(v___x_1265_, v___x_1266_);
if (v___x_1267_ == 0)
{
uint8_t v___x_1268_; 
v___x_1268_ = 1;
v___y_1217_ = v___x_1268_;
goto v___jp_1216_;
}
else
{
uint8_t v___x_1269_; 
v___x_1269_ = 0;
v___y_1217_ = v___x_1269_;
goto v___jp_1216_;
}
v___jp_1216_:
{
lean_object* v___x_1218_; lean_object* v___x_1219_; lean_object* v___x_1220_; lean_object* v___x_1221_; lean_object* v___x_1222_; lean_object* v___x_1223_; uint8_t v___x_1224_; lean_object* v___x_1225_; lean_object* v___x_1227_; 
v___x_1218_ = lean_array_get_borrowed(v___x_1167_, v___x_1173_, v___x_1214_);
v___x_1219_ = lean_string_utf8_byte_size(v___x_1218_);
lean_inc(v___x_1218_);
v___x_1220_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1220_, 0, v___x_1218_);
lean_ctor_set(v___x_1220_, 1, v_nb_1168_);
lean_ctor_set(v___x_1220_, 2, v___x_1219_);
v___x_1221_ = l_String_Slice_toNat_x21(v___x_1220_);
lean_dec_ref_known(v___x_1220_, 3);
v___x_1222_ = lean_array_get_borrowed(v___x_1167_, v___x_1173_, v___x_1215_);
v___x_1223_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__8___closed__11));
v___x_1224_ = lean_string_dec_eq(v___x_1222_, v___x_1223_);
v___x_1225_ = lean_box(v___x_1224_);
lean_inc(v___x_1221_);
if (v_isShared_1199_ == 0)
{
lean_ctor_set(v___x_1198_, 1, v___x_1225_);
lean_ctor_set(v___x_1198_, 0, v___x_1221_);
v___x_1227_ = v___x_1198_;
goto v_reusejp_1226_;
}
else
{
lean_object* v_reuseFailAlloc_1263_; 
v_reuseFailAlloc_1263_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1263_, 0, v___x_1221_);
lean_ctor_set(v_reuseFailAlloc_1263_, 1, v___x_1225_);
v___x_1227_ = v_reuseFailAlloc_1263_;
goto v_reusejp_1226_;
}
v_reusejp_1226_:
{
lean_object* v___x_1228_; lean_object* v___x_1230_; 
v___x_1228_ = lean_box(v___y_1217_);
if (v_isShared_1194_ == 0)
{
lean_ctor_set(v___x_1193_, 1, v___x_1227_);
lean_ctor_set(v___x_1193_, 0, v___x_1228_);
v___x_1230_ = v___x_1193_;
goto v_reusejp_1229_;
}
else
{
lean_object* v_reuseFailAlloc_1262_; 
v_reuseFailAlloc_1262_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1262_, 0, v___x_1228_);
lean_ctor_set(v_reuseFailAlloc_1262_, 1, v___x_1227_);
v___x_1230_ = v_reuseFailAlloc_1262_;
goto v_reusejp_1229_;
}
v_reusejp_1229_:
{
lean_object* v___x_1231_; lean_object* v___x_1232_; 
v___x_1231_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__7_spec__8___closed__3));
lean_inc_ref(v___x_1212_);
lean_inc_ref(v_fst_1149_);
lean_inc(v___x_1182_);
lean_inc_ref(v_snd_1148_);
lean_inc_ref(v_fst_1147_);
lean_inc(v_fst_1146_);
v___x_1232_ = l_List_forIn_x27_loop___at___00main_spec__5___redArg(v_fst_1146_, v_fst_1147_, v_snd_1148_, v___x_1182_, v___y_1217_, v___x_1221_, v___x_1222_, v_fst_1149_, v___x_1212_, v___x_1230_, v___x_1173_, v___x_1231_, v___x_1213_);
if (lean_obj_tag(v___x_1232_) == 0)
{
lean_object* v_a_1233_; uint8_t v___x_1234_; 
v_a_1233_ = lean_ctor_get(v___x_1232_, 0);
lean_inc(v_a_1233_);
lean_dec_ref_known(v___x_1232_, 1);
v___x_1234_ = lean_unbox(v_a_1233_);
if (v___x_1234_ == 0)
{
lean_object* v___x_1235_; uint8_t v___x_1236_; lean_object* v___x_1237_; 
v___x_1235_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__8___closed__10));
v___x_1236_ = lean_unbox(v_a_1233_);
lean_dec(v_a_1233_);
lean_inc_ref(v___x_1212_);
lean_inc(v___x_1182_);
lean_inc_ref(v_snd_1148_);
lean_inc_ref(v_fst_1149_);
lean_inc(v_fst_1146_);
lean_inc_ref(v_fst_1147_);
v___x_1237_ = l_List_forIn_x27_loop___at___00main_spec__6___redArg(v_fst_1147_, v_fst_1146_, v_fst_1149_, v_snd_1148_, v___x_1182_, v___x_1212_, v___x_1173_, v___x_1235_, v___x_1236_);
if (lean_obj_tag(v___x_1237_) == 0)
{
lean_object* v_a_1238_; uint8_t v___x_1239_; 
v_a_1238_ = lean_ctor_get(v___x_1237_, 0);
lean_inc(v_a_1238_);
lean_dec_ref_known(v___x_1237_, 1);
v___x_1239_ = lean_unbox(v_a_1238_);
lean_dec(v_a_1238_);
if (v___x_1239_ == 0)
{
lean_object* v___x_1240_; lean_object* v___x_1241_; lean_object* v___x_1242_; lean_object* v___x_1243_; lean_object* v___x_1244_; lean_object* v___x_1245_; 
v___x_1240_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__7_spec__8___closed__4));
v___x_1241_ = lean_string_append(v___x_1212_, v___x_1240_);
v___x_1242_ = lean_unsigned_to_nat(5u);
v___x_1243_ = lean_array_get(v___x_1167_, v___x_1173_, v___x_1242_);
lean_dec_ref(v___x_1173_);
v___x_1244_ = lean_string_append(v___x_1241_, v___x_1243_);
lean_dec(v___x_1243_);
v___x_1245_ = lp_batteries_IO_println___at___00Batteries_Tactic_Lint_lintCore_spec__3(v___x_1244_);
if (lean_obj_tag(v___x_1245_) == 0)
{
lean_dec_ref_known(v___x_1245_, 1);
goto v___jp_1163_;
}
else
{
lean_dec_ref(v_fst_1149_);
lean_dec_ref(v_snd_1148_);
lean_dec_ref(v_fst_1147_);
lean_dec(v_fst_1146_);
lean_dec(v_pi_1145_);
return v___x_1245_;
}
}
else
{
lean_dec_ref(v___x_1212_);
lean_dec_ref(v___x_1173_);
goto v___jp_1163_;
}
}
else
{
lean_object* v_a_1246_; lean_object* v___x_1248_; uint8_t v_isShared_1249_; uint8_t v_isSharedCheck_1253_; 
lean_dec_ref(v___x_1212_);
lean_dec_ref(v___x_1173_);
lean_dec_ref(v_fst_1149_);
lean_dec_ref(v_snd_1148_);
lean_dec_ref(v_fst_1147_);
lean_dec(v_fst_1146_);
lean_dec(v_pi_1145_);
v_a_1246_ = lean_ctor_get(v___x_1237_, 0);
v_isSharedCheck_1253_ = !lean_is_exclusive(v___x_1237_);
if (v_isSharedCheck_1253_ == 0)
{
v___x_1248_ = v___x_1237_;
v_isShared_1249_ = v_isSharedCheck_1253_;
goto v_resetjp_1247_;
}
else
{
lean_inc(v_a_1246_);
lean_dec(v___x_1237_);
v___x_1248_ = lean_box(0);
v_isShared_1249_ = v_isSharedCheck_1253_;
goto v_resetjp_1247_;
}
v_resetjp_1247_:
{
lean_object* v___x_1251_; 
if (v_isShared_1249_ == 0)
{
v___x_1251_ = v___x_1248_;
goto v_reusejp_1250_;
}
else
{
lean_object* v_reuseFailAlloc_1252_; 
v_reuseFailAlloc_1252_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1252_, 0, v_a_1246_);
v___x_1251_ = v_reuseFailAlloc_1252_;
goto v_reusejp_1250_;
}
v_reusejp_1250_:
{
return v___x_1251_;
}
}
}
}
else
{
lean_dec(v_a_1233_);
lean_dec_ref(v___x_1212_);
lean_dec_ref(v___x_1173_);
goto v___jp_1163_;
}
}
else
{
lean_object* v_a_1254_; lean_object* v___x_1256_; uint8_t v_isShared_1257_; uint8_t v_isSharedCheck_1261_; 
lean_dec_ref(v___x_1212_);
lean_dec_ref(v___x_1173_);
lean_dec_ref(v_fst_1149_);
lean_dec_ref(v_snd_1148_);
lean_dec_ref(v_fst_1147_);
lean_dec(v_fst_1146_);
lean_dec(v_pi_1145_);
v_a_1254_ = lean_ctor_get(v___x_1232_, 0);
v_isSharedCheck_1261_ = !lean_is_exclusive(v___x_1232_);
if (v_isSharedCheck_1261_ == 0)
{
v___x_1256_ = v___x_1232_;
v_isShared_1257_ = v_isSharedCheck_1261_;
goto v_resetjp_1255_;
}
else
{
lean_inc(v_a_1254_);
lean_dec(v___x_1232_);
v___x_1256_ = lean_box(0);
v_isShared_1257_ = v_isSharedCheck_1261_;
goto v_resetjp_1255_;
}
v_resetjp_1255_:
{
lean_object* v___x_1259_; 
if (v_isShared_1257_ == 0)
{
v___x_1259_ = v___x_1256_;
goto v_reusejp_1258_;
}
else
{
lean_object* v_reuseFailAlloc_1260_; 
v_reuseFailAlloc_1260_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1260_, 0, v_a_1254_);
v___x_1259_ = v_reuseFailAlloc_1260_;
goto v_reusejp_1258_;
}
v_reusejp_1258_:
{
return v___x_1259_;
}
}
}
}
}
}
}
else
{
lean_object* v___x_1270_; lean_object* v___x_1271_; lean_object* v___x_1272_; lean_object* v___x_1273_; lean_object* v___x_1274_; lean_object* v___x_1275_; 
lean_del_object(v___x_1198_);
lean_del_object(v___x_1193_);
v___x_1270_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__8___closed__15));
v___x_1271_ = lean_string_append(v___x_1212_, v___x_1270_);
v___x_1272_ = lean_unsigned_to_nat(5u);
v___x_1273_ = lean_array_get(v___x_1167_, v___x_1173_, v___x_1272_);
lean_dec_ref(v___x_1173_);
v___x_1274_ = lean_string_append(v___x_1271_, v___x_1273_);
lean_dec(v___x_1273_);
v___x_1275_ = lp_batteries_IO_println___at___00Batteries_Tactic_Lint_lintCore_spec__3(v___x_1274_);
if (lean_obj_tag(v___x_1275_) == 0)
{
lean_dec_ref_known(v___x_1275_, 1);
v_a_1156_ = v___x_1162_;
goto v___jp_1155_;
}
else
{
lean_dec_ref(v_fst_1149_);
lean_dec_ref(v_snd_1148_);
lean_dec_ref(v_fst_1147_);
lean_dec(v_fst_1146_);
lean_dec(v_pi_1145_);
return v___x_1275_;
}
}
}
}
}
}
v___jp_1163_:
{
lean_object* v___x_1164_; lean_object* v_flush_1165_; lean_object* v___x_1166_; 
v___x_1164_ = lean_get_stdout();
v_flush_1165_ = lean_ctor_get(v___x_1164_, 0);
lean_inc_ref(v_flush_1165_);
lean_dec_ref(v___x_1164_);
v___x_1166_ = lean_apply_1(v_flush_1165_, lean_box(0));
if (lean_obj_tag(v___x_1166_) == 0)
{
lean_dec_ref_known(v___x_1166_, 1);
v_a_1156_ = v___x_1162_;
goto v___jp_1155_;
}
else
{
lean_dec_ref(v_fst_1149_);
lean_dec_ref(v_snd_1148_);
lean_dec_ref(v_fst_1147_);
lean_dec(v_fst_1146_);
lean_dec(v_pi_1145_);
return v___x_1166_;
}
}
}
v___jp_1155_:
{
size_t v___x_1157_; size_t v___x_1158_; 
v___x_1157_ = ((size_t)1ULL);
v___x_1158_ = lean_usize_add(v_i_1152_, v___x_1157_);
v_i_1152_ = v___x_1158_;
v_b_1153_ = v_a_1156_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__7_spec__8___boxed(lean_object* v___x_1280_, lean_object* v___x_1281_, lean_object* v_pi_1282_, lean_object* v_fst_1283_, lean_object* v_fst_1284_, lean_object* v_snd_1285_, lean_object* v_fst_1286_, lean_object* v_as_1287_, lean_object* v_sz_1288_, lean_object* v_i_1289_, lean_object* v_b_1290_, lean_object* v___y_1291_){
_start:
{
size_t v_sz_boxed_1292_; size_t v_i_boxed_1293_; lean_object* v_res_1294_; 
v_sz_boxed_1292_ = lean_unbox_usize(v_sz_1288_);
lean_dec(v_sz_1288_);
v_i_boxed_1293_ = lean_unbox_usize(v_i_1289_);
lean_dec(v_i_1289_);
v_res_1294_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__7_spec__8(v___x_1280_, v___x_1281_, v_pi_1282_, v_fst_1283_, v_fst_1284_, v_snd_1285_, v_fst_1286_, v_as_1287_, v_sz_boxed_1292_, v_i_boxed_1293_, v_b_1290_);
lean_dec_ref(v_as_1287_);
lean_dec(v___x_1281_);
lean_dec(v___x_1280_);
return v_res_1294_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__7(lean_object* v___x_1295_, lean_object* v___x_1296_, lean_object* v_pi_1297_, lean_object* v_fst_1298_, lean_object* v_fst_1299_, lean_object* v_fst_1300_, lean_object* v_snd_1301_, lean_object* v_as_1302_, size_t v_sz_1303_, size_t v_i_1304_, lean_object* v_b_1305_){
_start:
{
lean_object* v_a_1308_; uint8_t v___x_1312_; 
v___x_1312_ = lean_usize_dec_lt(v_i_1304_, v_sz_1303_);
if (v___x_1312_ == 0)
{
lean_object* v___x_1313_; 
lean_dec_ref(v_snd_1301_);
lean_dec_ref(v_fst_1300_);
lean_dec(v_fst_1299_);
lean_dec_ref(v_fst_1298_);
lean_dec(v_pi_1297_);
v___x_1313_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_1313_, 0, v_b_1305_);
return v___x_1313_;
}
else
{
lean_object* v___x_1314_; lean_object* v___x_1319_; lean_object* v_nb_1320_; lean_object* v_a_1321_; lean_object* v___x_1322_; lean_object* v___x_1323_; lean_object* v___x_1324_; lean_object* v___x_1325_; lean_object* v___x_1326_; lean_object* v___x_1327_; lean_object* v___x_1328_; lean_object* v___x_1329_; uint8_t v___x_1330_; 
v___x_1314_ = lean_box(0);
v___x_1319_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__8___closed__1));
v_nb_1320_ = lean_unsigned_to_nat(0u);
v_a_1321_ = lean_array_uget_borrowed(v_as_1302_, v_i_1304_);
v___x_1322_ = ((lean_object*)(l_fmtBest___closed__1));
v___x_1323_ = lean_box(0);
v___x_1324_ = l_String_splitOnAux(v_a_1321_, v___x_1322_, v_nb_1320_, v_nb_1320_, v_nb_1320_, v___x_1323_);
v___x_1325_ = lean_array_mk(v___x_1324_);
v___x_1326_ = lean_array_get_borrowed(v___x_1319_, v___x_1325_, v_nb_1320_);
v___x_1327_ = lean_string_utf8_byte_size(v___x_1326_);
lean_inc(v___x_1326_);
v___x_1328_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1328_, 0, v___x_1326_);
lean_ctor_set(v___x_1328_, 1, v_nb_1320_);
lean_ctor_set(v___x_1328_, 2, v___x_1327_);
v___x_1329_ = l_String_Slice_toNat_x21(v___x_1328_);
lean_dec_ref_known(v___x_1328_, 3);
v___x_1330_ = lean_nat_dec_le(v___x_1295_, v___x_1329_);
if (v___x_1330_ == 0)
{
lean_dec(v___x_1329_);
lean_dec_ref(v___x_1325_);
v_a_1308_ = v___x_1314_;
goto v___jp_1307_;
}
else
{
uint8_t v___x_1331_; 
v___x_1331_ = lean_nat_dec_lt(v___x_1329_, v___x_1296_);
if (v___x_1331_ == 0)
{
lean_dec(v___x_1329_);
lean_dec_ref(v___x_1325_);
v_a_1308_ = v___x_1314_;
goto v___jp_1307_;
}
else
{
lean_object* v___x_1332_; lean_object* v___x_1333_; lean_object* v___x_1334_; lean_object* v_snd_1335_; lean_object* v_fst_1336_; lean_object* v_fst_1337_; lean_object* v_snd_1338_; lean_object* v___x_1339_; lean_object* v___x_1340_; lean_object* v_num_1341_; lean_object* v___x_1342_; lean_object* v_num_1343_; lean_object* v___x_1345_; uint8_t v_isShared_1346_; uint8_t v_isSharedCheck_1430_; 
v___x_1332_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__8___closed__2, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__8___closed__2_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__8___closed__2);
v___x_1333_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__8___closed__3, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__8___closed__3_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__8___closed__3);
v___x_1334_ = lean_array_get_borrowed(v___x_1332_, v___x_1333_, v___x_1329_);
v_snd_1335_ = lean_ctor_get(v___x_1334_, 1);
v_fst_1336_ = lean_ctor_get(v___x_1334_, 0);
v_fst_1337_ = lean_ctor_get(v_snd_1335_, 0);
v_snd_1338_ = lean_ctor_get(v_snd_1335_, 1);
v___x_1339_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__8___closed__4, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__8___closed__4_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__8___closed__4);
v___x_1340_ = l_Rat_mul(v_fst_1336_, v___x_1339_);
v_num_1341_ = lean_ctor_get(v___x_1340_, 0);
lean_inc(v_num_1341_);
lean_dec_ref(v___x_1340_);
v___x_1342_ = l_Rat_mul(v_fst_1337_, v___x_1339_);
v_num_1343_ = lean_ctor_get(v___x_1342_, 0);
v_isSharedCheck_1430_ = !lean_is_exclusive(v___x_1342_);
if (v_isSharedCheck_1430_ == 0)
{
lean_object* v_unused_1431_; 
v_unused_1431_ = lean_ctor_get(v___x_1342_, 1);
lean_dec(v_unused_1431_);
v___x_1345_ = v___x_1342_;
v_isShared_1346_ = v_isSharedCheck_1430_;
goto v_resetjp_1344_;
}
else
{
lean_inc(v_num_1343_);
lean_dec(v___x_1342_);
v___x_1345_ = lean_box(0);
v_isShared_1346_ = v_isSharedCheck_1430_;
goto v_resetjp_1344_;
}
v_resetjp_1344_:
{
lean_object* v___x_1347_; lean_object* v_num_1348_; lean_object* v___x_1350_; uint8_t v_isShared_1351_; uint8_t v_isSharedCheck_1428_; 
v___x_1347_ = l_Rat_mul(v_snd_1338_, v___x_1339_);
v_num_1348_ = lean_ctor_get(v___x_1347_, 0);
v_isSharedCheck_1428_ = !lean_is_exclusive(v___x_1347_);
if (v_isSharedCheck_1428_ == 0)
{
lean_object* v_unused_1429_; 
v_unused_1429_ = lean_ctor_get(v___x_1347_, 1);
lean_dec(v_unused_1429_);
v___x_1350_ = v___x_1347_;
v_isShared_1351_ = v_isSharedCheck_1428_;
goto v_resetjp_1349_;
}
else
{
lean_inc(v_num_1348_);
lean_dec(v___x_1347_);
v___x_1350_ = lean_box(0);
v_isShared_1351_ = v_isSharedCheck_1428_;
goto v_resetjp_1349_;
}
v_resetjp_1349_:
{
lean_object* v___x_1352_; lean_object* v___x_1353_; lean_object* v___x_1354_; lean_object* v___x_1355_; lean_object* v___x_1356_; lean_object* v___x_1357_; lean_object* v___x_1358_; lean_object* v___x_1359_; lean_object* v___x_1360_; lean_object* v___x_1361_; lean_object* v___x_1362_; lean_object* v___x_1363_; lean_object* v___x_1364_; uint8_t v___x_1365_; 
lean_inc(v_pi_1297_);
v___x_1352_ = l_Nat_reprFast(v_pi_1297_);
v___x_1353_ = lean_string_append(v___x_1352_, v___x_1322_);
v___x_1354_ = l_Nat_reprFast(v___x_1329_);
v___x_1355_ = lean_string_append(v___x_1353_, v___x_1354_);
lean_dec_ref(v___x_1354_);
v___x_1356_ = lean_string_append(v___x_1355_, v___x_1322_);
v___x_1357_ = l_Int_repr(v_num_1341_);
lean_dec(v_num_1341_);
v___x_1358_ = lean_string_append(v___x_1356_, v___x_1357_);
lean_dec_ref(v___x_1357_);
v___x_1359_ = lean_string_append(v___x_1358_, v___x_1322_);
v___x_1360_ = l_Int_repr(v_num_1343_);
lean_dec(v_num_1343_);
v___x_1361_ = lean_string_append(v___x_1359_, v___x_1360_);
lean_dec_ref(v___x_1360_);
v___x_1362_ = lean_string_append(v___x_1361_, v___x_1322_);
v___x_1363_ = l_Int_repr(v_num_1348_);
lean_dec(v_num_1348_);
v___x_1364_ = lean_string_append(v___x_1362_, v___x_1363_);
lean_dec_ref(v___x_1363_);
lean_inc(v___x_1334_);
v___x_1365_ = lp_erdos883_Erdos883_Asym_Box_isStrip(v___x_1334_);
if (v___x_1365_ == 0)
{
lean_object* v___x_1366_; lean_object* v___x_1367_; uint8_t v___y_1369_; lean_object* v___x_1416_; lean_object* v___x_1417_; lean_object* v___x_1418_; uint8_t v___x_1419_; 
v___x_1366_ = lean_unsigned_to_nat(3u);
v___x_1367_ = lean_unsigned_to_nat(4u);
v___x_1416_ = lean_unsigned_to_nat(2u);
v___x_1417_ = lean_array_get_borrowed(v___x_1319_, v___x_1325_, v___x_1416_);
v___x_1418_ = ((lean_object*)(l_kindStr___closed__0));
v___x_1419_ = lean_string_dec_eq(v___x_1417_, v___x_1418_);
if (v___x_1419_ == 0)
{
uint8_t v___x_1420_; 
v___x_1420_ = 1;
v___y_1369_ = v___x_1420_;
goto v___jp_1368_;
}
else
{
uint8_t v___x_1421_; 
v___x_1421_ = 0;
v___y_1369_ = v___x_1421_;
goto v___jp_1368_;
}
v___jp_1368_:
{
lean_object* v___x_1370_; lean_object* v___x_1371_; lean_object* v___x_1372_; lean_object* v___x_1373_; lean_object* v___x_1374_; lean_object* v___x_1375_; uint8_t v___x_1376_; lean_object* v___x_1377_; lean_object* v___x_1379_; 
v___x_1370_ = lean_array_get_borrowed(v___x_1319_, v___x_1325_, v___x_1366_);
v___x_1371_ = lean_string_utf8_byte_size(v___x_1370_);
lean_inc(v___x_1370_);
v___x_1372_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1372_, 0, v___x_1370_);
lean_ctor_set(v___x_1372_, 1, v_nb_1320_);
lean_ctor_set(v___x_1372_, 2, v___x_1371_);
v___x_1373_ = l_String_Slice_toNat_x21(v___x_1372_);
lean_dec_ref_known(v___x_1372_, 3);
v___x_1374_ = lean_array_get_borrowed(v___x_1319_, v___x_1325_, v___x_1367_);
v___x_1375_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__8___closed__11));
v___x_1376_ = lean_string_dec_eq(v___x_1374_, v___x_1375_);
v___x_1377_ = lean_box(v___x_1376_);
lean_inc(v___x_1373_);
if (v_isShared_1351_ == 0)
{
lean_ctor_set(v___x_1350_, 1, v___x_1377_);
lean_ctor_set(v___x_1350_, 0, v___x_1373_);
v___x_1379_ = v___x_1350_;
goto v_reusejp_1378_;
}
else
{
lean_object* v_reuseFailAlloc_1415_; 
v_reuseFailAlloc_1415_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1415_, 0, v___x_1373_);
lean_ctor_set(v_reuseFailAlloc_1415_, 1, v___x_1377_);
v___x_1379_ = v_reuseFailAlloc_1415_;
goto v_reusejp_1378_;
}
v_reusejp_1378_:
{
lean_object* v___x_1380_; lean_object* v___x_1382_; 
v___x_1380_ = lean_box(v___y_1369_);
if (v_isShared_1346_ == 0)
{
lean_ctor_set(v___x_1345_, 1, v___x_1379_);
lean_ctor_set(v___x_1345_, 0, v___x_1380_);
v___x_1382_ = v___x_1345_;
goto v_reusejp_1381_;
}
else
{
lean_object* v_reuseFailAlloc_1414_; 
v_reuseFailAlloc_1414_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v_reuseFailAlloc_1414_, 0, v___x_1380_);
lean_ctor_set(v_reuseFailAlloc_1414_, 1, v___x_1379_);
v___x_1382_ = v_reuseFailAlloc_1414_;
goto v_reusejp_1381_;
}
v_reusejp_1381_:
{
lean_object* v___x_1383_; lean_object* v___x_1384_; 
v___x_1383_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__7_spec__8___closed__3));
lean_inc_ref(v___x_1364_);
lean_inc_ref(v_fst_1300_);
lean_inc(v___x_1334_);
lean_inc_ref(v_snd_1301_);
lean_inc_ref(v_fst_1298_);
lean_inc(v_fst_1299_);
v___x_1384_ = l_List_forIn_x27_loop___at___00main_spec__5___redArg(v_fst_1299_, v_fst_1298_, v_snd_1301_, v___x_1334_, v___y_1369_, v___x_1373_, v___x_1374_, v_fst_1300_, v___x_1364_, v___x_1382_, v___x_1325_, v___x_1383_, v___x_1365_);
if (lean_obj_tag(v___x_1384_) == 0)
{
lean_object* v_a_1385_; uint8_t v___x_1386_; 
v_a_1385_ = lean_ctor_get(v___x_1384_, 0);
lean_inc(v_a_1385_);
lean_dec_ref_known(v___x_1384_, 1);
v___x_1386_ = lean_unbox(v_a_1385_);
if (v___x_1386_ == 0)
{
lean_object* v___x_1387_; uint8_t v___x_1388_; lean_object* v___x_1389_; 
v___x_1387_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__8___closed__10));
v___x_1388_ = lean_unbox(v_a_1385_);
lean_dec(v_a_1385_);
lean_inc_ref(v___x_1364_);
lean_inc(v___x_1334_);
lean_inc_ref(v_snd_1301_);
lean_inc_ref(v_fst_1300_);
lean_inc(v_fst_1299_);
lean_inc_ref(v_fst_1298_);
v___x_1389_ = l_List_forIn_x27_loop___at___00main_spec__6___redArg(v_fst_1298_, v_fst_1299_, v_fst_1300_, v_snd_1301_, v___x_1334_, v___x_1364_, v___x_1325_, v___x_1387_, v___x_1388_);
if (lean_obj_tag(v___x_1389_) == 0)
{
lean_object* v_a_1390_; uint8_t v___x_1391_; 
v_a_1390_ = lean_ctor_get(v___x_1389_, 0);
lean_inc(v_a_1390_);
lean_dec_ref_known(v___x_1389_, 1);
v___x_1391_ = lean_unbox(v_a_1390_);
lean_dec(v_a_1390_);
if (v___x_1391_ == 0)
{
lean_object* v___x_1392_; lean_object* v___x_1393_; lean_object* v___x_1394_; lean_object* v___x_1395_; lean_object* v___x_1396_; lean_object* v___x_1397_; 
v___x_1392_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__7_spec__8___closed__4));
v___x_1393_ = lean_string_append(v___x_1364_, v___x_1392_);
v___x_1394_ = lean_unsigned_to_nat(5u);
v___x_1395_ = lean_array_get(v___x_1319_, v___x_1325_, v___x_1394_);
lean_dec_ref(v___x_1325_);
v___x_1396_ = lean_string_append(v___x_1393_, v___x_1395_);
lean_dec(v___x_1395_);
v___x_1397_ = lp_batteries_IO_println___at___00Batteries_Tactic_Lint_lintCore_spec__3(v___x_1396_);
if (lean_obj_tag(v___x_1397_) == 0)
{
lean_dec_ref_known(v___x_1397_, 1);
goto v___jp_1315_;
}
else
{
lean_dec_ref(v_snd_1301_);
lean_dec_ref(v_fst_1300_);
lean_dec(v_fst_1299_);
lean_dec_ref(v_fst_1298_);
lean_dec(v_pi_1297_);
return v___x_1397_;
}
}
else
{
lean_dec_ref(v___x_1364_);
lean_dec_ref(v___x_1325_);
goto v___jp_1315_;
}
}
else
{
lean_object* v_a_1398_; lean_object* v___x_1400_; uint8_t v_isShared_1401_; uint8_t v_isSharedCheck_1405_; 
lean_dec_ref(v___x_1364_);
lean_dec_ref(v___x_1325_);
lean_dec_ref(v_snd_1301_);
lean_dec_ref(v_fst_1300_);
lean_dec(v_fst_1299_);
lean_dec_ref(v_fst_1298_);
lean_dec(v_pi_1297_);
v_a_1398_ = lean_ctor_get(v___x_1389_, 0);
v_isSharedCheck_1405_ = !lean_is_exclusive(v___x_1389_);
if (v_isSharedCheck_1405_ == 0)
{
v___x_1400_ = v___x_1389_;
v_isShared_1401_ = v_isSharedCheck_1405_;
goto v_resetjp_1399_;
}
else
{
lean_inc(v_a_1398_);
lean_dec(v___x_1389_);
v___x_1400_ = lean_box(0);
v_isShared_1401_ = v_isSharedCheck_1405_;
goto v_resetjp_1399_;
}
v_resetjp_1399_:
{
lean_object* v___x_1403_; 
if (v_isShared_1401_ == 0)
{
v___x_1403_ = v___x_1400_;
goto v_reusejp_1402_;
}
else
{
lean_object* v_reuseFailAlloc_1404_; 
v_reuseFailAlloc_1404_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1404_, 0, v_a_1398_);
v___x_1403_ = v_reuseFailAlloc_1404_;
goto v_reusejp_1402_;
}
v_reusejp_1402_:
{
return v___x_1403_;
}
}
}
}
else
{
lean_dec(v_a_1385_);
lean_dec_ref(v___x_1364_);
lean_dec_ref(v___x_1325_);
goto v___jp_1315_;
}
}
else
{
lean_object* v_a_1406_; lean_object* v___x_1408_; uint8_t v_isShared_1409_; uint8_t v_isSharedCheck_1413_; 
lean_dec_ref(v___x_1364_);
lean_dec_ref(v___x_1325_);
lean_dec_ref(v_snd_1301_);
lean_dec_ref(v_fst_1300_);
lean_dec(v_fst_1299_);
lean_dec_ref(v_fst_1298_);
lean_dec(v_pi_1297_);
v_a_1406_ = lean_ctor_get(v___x_1384_, 0);
v_isSharedCheck_1413_ = !lean_is_exclusive(v___x_1384_);
if (v_isSharedCheck_1413_ == 0)
{
v___x_1408_ = v___x_1384_;
v_isShared_1409_ = v_isSharedCheck_1413_;
goto v_resetjp_1407_;
}
else
{
lean_inc(v_a_1406_);
lean_dec(v___x_1384_);
v___x_1408_ = lean_box(0);
v_isShared_1409_ = v_isSharedCheck_1413_;
goto v_resetjp_1407_;
}
v_resetjp_1407_:
{
lean_object* v___x_1411_; 
if (v_isShared_1409_ == 0)
{
v___x_1411_ = v___x_1408_;
goto v_reusejp_1410_;
}
else
{
lean_object* v_reuseFailAlloc_1412_; 
v_reuseFailAlloc_1412_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1412_, 0, v_a_1406_);
v___x_1411_ = v_reuseFailAlloc_1412_;
goto v_reusejp_1410_;
}
v_reusejp_1410_:
{
return v___x_1411_;
}
}
}
}
}
}
}
else
{
lean_object* v___x_1422_; lean_object* v___x_1423_; lean_object* v___x_1424_; lean_object* v___x_1425_; lean_object* v___x_1426_; lean_object* v___x_1427_; 
lean_del_object(v___x_1350_);
lean_del_object(v___x_1345_);
v___x_1422_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__8___closed__15));
v___x_1423_ = lean_string_append(v___x_1364_, v___x_1422_);
v___x_1424_ = lean_unsigned_to_nat(5u);
v___x_1425_ = lean_array_get(v___x_1319_, v___x_1325_, v___x_1424_);
lean_dec_ref(v___x_1325_);
v___x_1426_ = lean_string_append(v___x_1423_, v___x_1425_);
lean_dec(v___x_1425_);
v___x_1427_ = lp_batteries_IO_println___at___00Batteries_Tactic_Lint_lintCore_spec__3(v___x_1426_);
if (lean_obj_tag(v___x_1427_) == 0)
{
lean_dec_ref_known(v___x_1427_, 1);
v_a_1308_ = v___x_1314_;
goto v___jp_1307_;
}
else
{
lean_dec_ref(v_snd_1301_);
lean_dec_ref(v_fst_1300_);
lean_dec(v_fst_1299_);
lean_dec_ref(v_fst_1298_);
lean_dec(v_pi_1297_);
return v___x_1427_;
}
}
}
}
}
}
v___jp_1315_:
{
lean_object* v___x_1316_; lean_object* v_flush_1317_; lean_object* v___x_1318_; 
v___x_1316_ = lean_get_stdout();
v_flush_1317_ = lean_ctor_get(v___x_1316_, 0);
lean_inc_ref(v_flush_1317_);
lean_dec_ref(v___x_1316_);
v___x_1318_ = lean_apply_1(v_flush_1317_, lean_box(0));
if (lean_obj_tag(v___x_1318_) == 0)
{
lean_dec_ref_known(v___x_1318_, 1);
v_a_1308_ = v___x_1314_;
goto v___jp_1307_;
}
else
{
lean_dec_ref(v_snd_1301_);
lean_dec_ref(v_fst_1300_);
lean_dec(v_fst_1299_);
lean_dec_ref(v_fst_1298_);
lean_dec(v_pi_1297_);
return v___x_1318_;
}
}
}
v___jp_1307_:
{
size_t v___x_1309_; size_t v___x_1310_; lean_object* v___x_1311_; 
v___x_1309_ = ((size_t)1ULL);
v___x_1310_ = lean_usize_add(v_i_1304_, v___x_1309_);
v___x_1311_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00__private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__7_spec__8(v___x_1295_, v___x_1296_, v_pi_1297_, v_fst_1299_, v_fst_1298_, v_snd_1301_, v_fst_1300_, v_as_1302_, v_sz_1303_, v___x_1310_, v_a_1308_);
return v___x_1311_;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__7___boxed(lean_object* v___x_1432_, lean_object* v___x_1433_, lean_object* v_pi_1434_, lean_object* v_fst_1435_, lean_object* v_fst_1436_, lean_object* v_fst_1437_, lean_object* v_snd_1438_, lean_object* v_as_1439_, lean_object* v_sz_1440_, lean_object* v_i_1441_, lean_object* v_b_1442_, lean_object* v___y_1443_){
_start:
{
size_t v_sz_boxed_1444_; size_t v_i_boxed_1445_; lean_object* v_res_1446_; 
v_sz_boxed_1444_ = lean_unbox_usize(v_sz_1440_);
lean_dec(v_sz_1440_);
v_i_boxed_1445_ = lean_unbox_usize(v_i_1441_);
lean_dec(v_i_1441_);
v_res_1446_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__7(v___x_1432_, v___x_1433_, v_pi_1434_, v_fst_1435_, v_fst_1436_, v_fst_1437_, v_snd_1438_, v_as_1439_, v_sz_boxed_1444_, v_i_boxed_1445_, v_b_1442_);
lean_dec_ref(v_as_1439_);
lean_dec(v___x_1433_);
lean_dec(v___x_1432_);
return v_res_1446_;
}
}
static lean_object* _init_l_main___closed__4(void){
_start:
{
lean_object* v___x_1451_; lean_object* v___x_1452_; 
v___x_1451_ = lean_obj_once(&l_List_forIn_x27_loop___at___00bestAt_spec__0___redArg___closed__1, &l_List_forIn_x27_loop___at___00bestAt_spec__0___redArg___closed__1_once, _init_l_List_forIn_x27_loop___at___00bestAt_spec__0___redArg___closed__1);
v___x_1452_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1452_, 0, v___x_1451_);
lean_ctor_set(v___x_1452_, 1, v___x_1451_);
return v___x_1452_;
}
}
static lean_object* _init_l_main___closed__5(void){
_start:
{
lean_object* v___x_1453_; lean_object* v_nb_1454_; lean_object* v___x_1455_; 
v___x_1453_ = lean_obj_once(&l_main___closed__4, &l_main___closed__4_once, _init_l_main___closed__4);
v_nb_1454_ = lean_unsigned_to_nat(0u);
v___x_1455_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1455_, 0, v_nb_1454_);
lean_ctor_set(v___x_1455_, 1, v___x_1453_);
return v___x_1455_;
}
}
static lean_object* _init_l_main___closed__6(void){
_start:
{
lean_object* v___x_1456_; lean_object* v___x_1457_; lean_object* v___x_1458_; 
v___x_1456_ = lean_obj_once(&l_main___closed__5, &l_main___closed__5_once, _init_l_main___closed__5);
v___x_1457_ = lp_erdos883_Erdos883_Asym_K1;
v___x_1458_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1458_, 0, v___x_1457_);
lean_ctor_set(v___x_1458_, 1, v___x_1456_);
return v___x_1458_;
}
}
static lean_object* _init_l_main___closed__8(void){
_start:
{
lean_object* v___x_1461_; lean_object* v___x_1462_; lean_object* v___x_1463_; 
v___x_1461_ = lean_obj_once(&l_main___closed__4, &l_main___closed__4_once, _init_l_main___closed__4);
v___x_1462_ = lean_obj_once(&l_List_forIn_x27_loop___at___00bestAt_spec__0___redArg___closed__1, &l_List_forIn_x27_loop___at___00bestAt_spec__0___redArg___closed__1_once, _init_l_List_forIn_x27_loop___at___00bestAt_spec__0___redArg___closed__1);
v___x_1463_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_1463_, 0, v___x_1462_);
lean_ctor_set(v___x_1463_, 1, v___x_1461_);
return v___x_1463_;
}
}
static lean_object* _init_l_main___closed__10(void){
_start:
{
lean_object* v___x_1465_; lean_object* v___x_1466_; 
v___x_1465_ = lp_erdos883_Erdos883_Asym_Box_VALS;
v___x_1466_ = l_List_lengthTR___redArg(v___x_1465_);
return v___x_1466_;
}
}
static lean_object* _init_l_main___closed__11(void){
_start:
{
lean_object* v___x_1467_; lean_object* v___x_1468_; 
v___x_1467_ = lean_obj_once(&l_main___closed__10, &l_main___closed__10_once, _init_l_main___closed__10);
v___x_1468_ = l_Nat_reprFast(v___x_1467_);
return v___x_1468_;
}
}
static lean_object* _init_l_main___closed__12(void){
_start:
{
lean_object* v___x_1469_; lean_object* v___x_1470_; lean_object* v___x_1471_; 
v___x_1469_ = lean_obj_once(&l_main___closed__11, &l_main___closed__11_once, _init_l_main___closed__11);
v___x_1470_ = ((lean_object*)(l_main___closed__9));
v___x_1471_ = lean_string_append(v___x_1470_, v___x_1469_);
return v___x_1471_;
}
}
static lean_object* _init_l_main___closed__13(void){
_start:
{
lean_object* v___x_1472_; lean_object* v___x_1473_; 
v___x_1472_ = lp_erdos883_Erdos883_Asym_Box_VALS;
v___x_1473_ = l_litL(v___x_1472_);
return v___x_1473_;
}
}
static lean_object* _init_l_main___closed__14(void){
_start:
{
lean_object* v___x_1474_; lean_object* v___x_1475_; 
v___x_1474_ = lean_unsigned_to_nat(2u);
v___x_1475_ = lp_mathlib_Nat_cast___at___00Mathlib_Tactic_Linarith_SimplexAlgorithm_postprocess_spec__0(v___x_1474_);
return v___x_1475_;
}
}
static lean_object* _init_l_main___closed__15(void){
_start:
{
lean_object* v___x_1476_; lean_object* v___x_1477_; lean_object* v___x_1478_; lean_object* v___x_1479_; 
v___x_1476_ = lean_obj_once(&l_List_forIn_x27_loop___at___00bestAt_spec__0___redArg___closed__1, &l_List_forIn_x27_loop___at___00bestAt_spec__0___redArg___closed__1_once, _init_l_List_forIn_x27_loop___at___00bestAt_spec__0___redArg___closed__1);
v___x_1477_ = lp_erdos883_Erdos883_Asym_Box_VALS;
v___x_1478_ = lean_obj_once(&l_main___closed__14, &l_main___closed__14_once, _init_l_main___closed__14);
v___x_1479_ = lp_erdos883_Erdos883_Asym_Box_cumL(v___x_1478_, v___x_1477_, v___x_1476_);
return v___x_1479_;
}
}
static lean_object* _init_l_main___closed__16(void){
_start:
{
lean_object* v___x_1480_; lean_object* v___x_1481_; 
v___x_1480_ = lean_obj_once(&l_main___closed__15, &l_main___closed__15_once, _init_l_main___closed__15);
v___x_1481_ = l_litL(v___x_1480_);
return v___x_1481_;
}
}
static lean_object* _init_l_main___closed__17(void){
_start:
{
lean_object* v___x_1482_; lean_object* v___x_1483_; 
v___x_1482_ = lean_unsigned_to_nat(1u);
v___x_1483_ = lp_mathlib_Nat_cast___at___00Mathlib_Tactic_Linarith_SimplexAlgorithm_postprocess_spec__0(v___x_1482_);
return v___x_1483_;
}
}
static lean_object* _init_l_main___closed__18(void){
_start:
{
lean_object* v___x_1484_; lean_object* v___x_1485_; lean_object* v___x_1486_; lean_object* v___x_1487_; 
v___x_1484_ = lean_obj_once(&l_List_forIn_x27_loop___at___00bestAt_spec__0___redArg___closed__1, &l_List_forIn_x27_loop___at___00bestAt_spec__0___redArg___closed__1_once, _init_l_List_forIn_x27_loop___at___00bestAt_spec__0___redArg___closed__1);
v___x_1485_ = lp_erdos883_Erdos883_Asym_Box_VALS;
v___x_1486_ = lean_obj_once(&l_main___closed__17, &l_main___closed__17_once, _init_l_main___closed__17);
v___x_1487_ = lp_erdos883_Erdos883_Asym_Box_cumL(v___x_1486_, v___x_1485_, v___x_1484_);
return v___x_1487_;
}
}
static lean_object* _init_l_main___closed__19(void){
_start:
{
lean_object* v___x_1488_; lean_object* v___x_1489_; 
v___x_1488_ = lean_obj_once(&l_main___closed__18, &l_main___closed__18_once, _init_l_main___closed__18);
v___x_1489_ = l_litL(v___x_1488_);
return v___x_1489_;
}
}
LEAN_EXPORT lean_object* _lean_main(lean_object* v_args_1490_){
_start:
{
lean_object* v___x_1492_; lean_object* v_nb_1493_; lean_object* v___x_1494_; lean_object* v___x_1495_; uint8_t v___x_1496_; 
v___x_1492_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__8___closed__1));
v_nb_1493_ = lean_unsigned_to_nat(0u);
v___x_1494_ = l_List_get_x21Internal___redArg(v___x_1492_, v_args_1490_, v_nb_1493_);
v___x_1495_ = ((lean_object*)(l_main___closed__0));
v___x_1496_ = lean_string_dec_eq(v___x_1494_, v___x_1495_);
if (v___x_1496_ == 0)
{
lean_object* v___x_1497_; uint8_t v___x_1498_; 
v___x_1497_ = ((lean_object*)(l_main___closed__1));
v___x_1498_ = lean_string_dec_eq(v___x_1494_, v___x_1497_);
if (v___x_1498_ == 0)
{
lean_object* v___x_1499_; uint8_t v___x_1500_; 
v___x_1499_ = ((lean_object*)(l_main___closed__2));
v___x_1500_ = lean_string_dec_eq(v___x_1494_, v___x_1499_);
if (v___x_1500_ == 0)
{
lean_object* v___x_1501_; uint8_t v___x_1502_; 
v___x_1501_ = ((lean_object*)(l_main___closed__3));
v___x_1502_ = lean_string_dec_eq(v___x_1494_, v___x_1501_);
if (v___x_1502_ == 0)
{
lean_object* v___x_1503_; lean_object* v___x_1504_; lean_object* v_pi_1505_; lean_object* v___x_1506_; lean_object* v___x_1507_; lean_object* v___x_1508_; lean_object* v_snd_1509_; lean_object* v_snd_1510_; lean_object* v_fst_1511_; lean_object* v_fst_1512_; lean_object* v_fst_1513_; lean_object* v_snd_1514_; lean_object* v___x_1515_; lean_object* v___x_1516_; lean_object* v___x_1517_; lean_object* v___x_1518_; lean_object* v___x_1519_; lean_object* v___x_1520_; lean_object* v___x_1521_; lean_object* v___x_1522_; lean_object* v___x_1523_; lean_object* v___x_1524_; lean_object* v_idx_1525_; lean_object* v___x_1526_; lean_object* v_en_1527_; lean_object* v___x_1528_; lean_object* v_mode_1529_; lean_object* v___x_1530_; lean_object* v___x_1531_; lean_object* v___x_1532_; lean_object* v___x_1533_; lean_object* v_bs_1534_; lean_object* v___x_1535_; 
v___x_1503_ = lean_string_utf8_byte_size(v___x_1494_);
v___x_1504_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1504_, 0, v___x_1494_);
lean_ctor_set(v___x_1504_, 1, v_nb_1493_);
lean_ctor_set(v___x_1504_, 2, v___x_1503_);
v_pi_1505_ = l_String_Slice_toNat_x21(v___x_1504_);
lean_dec_ref_known(v___x_1504_, 3);
v___x_1506_ = lp_erdos883_Erdos883_Asym_plateaus;
v___x_1507_ = lean_obj_once(&l_main___closed__6, &l_main___closed__6_once, _init_l_main___closed__6);
lean_inc(v_pi_1505_);
v___x_1508_ = l_List_getD___redArg(v___x_1506_, v_pi_1505_, v___x_1507_);
v_snd_1509_ = lean_ctor_get(v___x_1508_, 1);
lean_inc(v_snd_1509_);
v_snd_1510_ = lean_ctor_get(v_snd_1509_, 1);
lean_inc(v_snd_1510_);
v_fst_1511_ = lean_ctor_get(v___x_1508_, 0);
lean_inc(v_fst_1511_);
lean_dec(v___x_1508_);
v_fst_1512_ = lean_ctor_get(v_snd_1509_, 0);
lean_inc(v_fst_1512_);
lean_dec(v_snd_1509_);
v_fst_1513_ = lean_ctor_get(v_snd_1510_, 0);
lean_inc(v_fst_1513_);
v_snd_1514_ = lean_ctor_get(v_snd_1510_, 1);
lean_inc(v_snd_1514_);
lean_dec(v_snd_1510_);
v___x_1515_ = lean_unsigned_to_nat(1u);
v___x_1516_ = l_List_get_x21Internal___redArg(v___x_1492_, v_args_1490_, v___x_1515_);
v___x_1517_ = lean_string_utf8_byte_size(v___x_1516_);
v___x_1518_ = lean_unsigned_to_nat(2u);
v___x_1519_ = l_List_get_x21Internal___redArg(v___x_1492_, v_args_1490_, v___x_1518_);
v___x_1520_ = lean_string_utf8_byte_size(v___x_1519_);
v___x_1521_ = lean_unsigned_to_nat(3u);
v___x_1522_ = l_List_get_x21Internal___redArg(v___x_1492_, v_args_1490_, v___x_1521_);
lean_dec(v_args_1490_);
v___x_1523_ = lean_string_utf8_byte_size(v___x_1522_);
v___x_1524_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1524_, 0, v___x_1516_);
lean_ctor_set(v___x_1524_, 1, v_nb_1493_);
lean_ctor_set(v___x_1524_, 2, v___x_1517_);
v_idx_1525_ = l_String_Slice_toNat_x21(v___x_1524_);
lean_dec_ref_known(v___x_1524_, 3);
v___x_1526_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1526_, 0, v___x_1519_);
lean_ctor_set(v___x_1526_, 1, v_nb_1493_);
lean_ctor_set(v___x_1526_, 2, v___x_1520_);
v_en_1527_ = l_String_Slice_toNat_x21(v___x_1526_);
lean_dec_ref_known(v___x_1526_, 3);
v___x_1528_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1528_, 0, v___x_1522_);
lean_ctor_set(v___x_1528_, 1, v_nb_1493_);
lean_ctor_set(v___x_1528_, 2, v___x_1523_);
v_mode_1529_ = l_String_Slice_toNat_x21(v___x_1528_);
lean_dec_ref_known(v___x_1528_, 3);
v___x_1530_ = lean_nat_sub(v_en_1527_, v_idx_1525_);
lean_dec(v_en_1527_);
v___x_1531_ = lp_erdos883_Erdos883_Asym_Box_boxes;
lean_inc(v_idx_1525_);
v___x_1532_ = l_List_drop___redArg(v_idx_1525_, v___x_1531_);
v___x_1533_ = ((lean_object*)(l_main___closed__7));
lean_inc(v___x_1532_);
v_bs_1534_ = l___private_Init_Data_List_Impl_0__List_takeTR_go___redArg(v___x_1532_, v___x_1532_, v___x_1530_, v___x_1533_);
lean_dec(v___x_1532_);
v___x_1535_ = l_List_forIn_x27_loop___at___00main_spec__2___redArg(v_pi_1505_, v_fst_1511_, v_fst_1512_, v_fst_1513_, v_snd_1514_, v_mode_1529_, v_bs_1534_, v_bs_1534_, v_idx_1525_);
lean_dec(v_bs_1534_);
lean_dec(v_mode_1529_);
if (lean_obj_tag(v___x_1535_) == 0)
{
lean_object* v___x_1537_; uint8_t v_isShared_1538_; uint8_t v_isSharedCheck_1543_; 
v_isSharedCheck_1543_ = !lean_is_exclusive(v___x_1535_);
if (v_isSharedCheck_1543_ == 0)
{
lean_object* v_unused_1544_; 
v_unused_1544_ = lean_ctor_get(v___x_1535_, 0);
lean_dec(v_unused_1544_);
v___x_1537_ = v___x_1535_;
v_isShared_1538_ = v_isSharedCheck_1543_;
goto v_resetjp_1536_;
}
else
{
lean_dec(v___x_1535_);
v___x_1537_ = lean_box(0);
v_isShared_1538_ = v_isSharedCheck_1543_;
goto v_resetjp_1536_;
}
v_resetjp_1536_:
{
lean_object* v___x_1539_; lean_object* v___x_1541_; 
v___x_1539_ = lean_box(0);
if (v_isShared_1538_ == 0)
{
lean_ctor_set(v___x_1537_, 0, v___x_1539_);
v___x_1541_ = v___x_1537_;
goto v_reusejp_1540_;
}
else
{
lean_object* v_reuseFailAlloc_1542_; 
v_reuseFailAlloc_1542_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1542_, 0, v___x_1539_);
v___x_1541_ = v_reuseFailAlloc_1542_;
goto v_reusejp_1540_;
}
v_reusejp_1540_:
{
return v___x_1541_;
}
}
}
else
{
lean_object* v_a_1545_; lean_object* v___x_1547_; uint8_t v_isShared_1548_; uint8_t v_isSharedCheck_1552_; 
v_a_1545_ = lean_ctor_get(v___x_1535_, 0);
v_isSharedCheck_1552_ = !lean_is_exclusive(v___x_1535_);
if (v_isSharedCheck_1552_ == 0)
{
v___x_1547_ = v___x_1535_;
v_isShared_1548_ = v_isSharedCheck_1552_;
goto v_resetjp_1546_;
}
else
{
lean_inc(v_a_1545_);
lean_dec(v___x_1535_);
v___x_1547_ = lean_box(0);
v_isShared_1548_ = v_isSharedCheck_1552_;
goto v_resetjp_1546_;
}
v_resetjp_1546_:
{
lean_object* v___x_1550_; 
if (v_isShared_1548_ == 0)
{
v___x_1550_ = v___x_1547_;
goto v_reusejp_1549_;
}
else
{
lean_object* v_reuseFailAlloc_1551_; 
v_reuseFailAlloc_1551_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1551_, 0, v_a_1545_);
v___x_1550_ = v_reuseFailAlloc_1551_;
goto v_reusejp_1549_;
}
v_reusejp_1549_:
{
return v___x_1550_;
}
}
}
}
else
{
lean_object* v___x_1553_; lean_object* v___x_1554_; lean_object* v___x_1555_; lean_object* v___x_1556_; lean_object* v_pi_1557_; lean_object* v___x_1558_; lean_object* v___x_1559_; lean_object* v___x_1560_; lean_object* v_snd_1561_; lean_object* v_snd_1562_; lean_object* v_fst_1563_; lean_object* v_fst_1564_; lean_object* v_fst_1565_; lean_object* v_snd_1566_; lean_object* v___x_1567_; lean_object* v___x_1568_; lean_object* v___x_1569_; lean_object* v___x_1570_; lean_object* v_bi_1571_; lean_object* v___x_1572_; lean_object* v___x_1573_; lean_object* v_box_1574_; lean_object* v___x_1575_; lean_object* v___x_1576_; lean_object* v___x_1577_; 
lean_dec(v___x_1494_);
v___x_1553_ = lean_unsigned_to_nat(1u);
v___x_1554_ = l_List_get_x21Internal___redArg(v___x_1492_, v_args_1490_, v___x_1553_);
v___x_1555_ = lean_string_utf8_byte_size(v___x_1554_);
v___x_1556_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1556_, 0, v___x_1554_);
lean_ctor_set(v___x_1556_, 1, v_nb_1493_);
lean_ctor_set(v___x_1556_, 2, v___x_1555_);
v_pi_1557_ = l_String_Slice_toNat_x21(v___x_1556_);
lean_dec_ref_known(v___x_1556_, 3);
v___x_1558_ = lp_erdos883_Erdos883_Asym_plateaus;
v___x_1559_ = lean_obj_once(&l_main___closed__6, &l_main___closed__6_once, _init_l_main___closed__6);
v___x_1560_ = l_List_getD___redArg(v___x_1558_, v_pi_1557_, v___x_1559_);
v_snd_1561_ = lean_ctor_get(v___x_1560_, 1);
lean_inc(v_snd_1561_);
v_snd_1562_ = lean_ctor_get(v_snd_1561_, 1);
lean_inc(v_snd_1562_);
v_fst_1563_ = lean_ctor_get(v___x_1560_, 0);
lean_inc(v_fst_1563_);
lean_dec(v___x_1560_);
v_fst_1564_ = lean_ctor_get(v_snd_1561_, 0);
lean_inc(v_fst_1564_);
lean_dec(v_snd_1561_);
v_fst_1565_ = lean_ctor_get(v_snd_1562_, 0);
lean_inc(v_fst_1565_);
v_snd_1566_ = lean_ctor_get(v_snd_1562_, 1);
lean_inc(v_snd_1566_);
lean_dec(v_snd_1562_);
v___x_1567_ = lean_unsigned_to_nat(2u);
v___x_1568_ = l_List_get_x21Internal___redArg(v___x_1492_, v_args_1490_, v___x_1567_);
lean_dec(v_args_1490_);
v___x_1569_ = lean_string_utf8_byte_size(v___x_1568_);
v___x_1570_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1570_, 0, v___x_1568_);
lean_ctor_set(v___x_1570_, 1, v_nb_1493_);
lean_ctor_set(v___x_1570_, 2, v___x_1569_);
v_bi_1571_ = l_String_Slice_toNat_x21(v___x_1570_);
lean_dec_ref_known(v___x_1570_, 3);
v___x_1572_ = lp_erdos883_Erdos883_Asym_Box_boxes;
v___x_1573_ = lean_obj_once(&l_main___closed__8, &l_main___closed__8_once, _init_l_main___closed__8);
v_box_1574_ = l_List_getD___redArg(v___x_1572_, v_bi_1571_, v___x_1573_);
v___x_1575_ = ((lean_object*)(l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00main_spec__2_spec__2___redArg___closed__3));
v___x_1576_ = lean_box(0);
v___x_1577_ = l_List_forIn_x27_loop___at___00main_spec__4___redArg(v_fst_1564_, v_fst_1563_, v_snd_1566_, v_box_1574_, v_fst_1565_, v___x_1575_, v___x_1576_);
if (lean_obj_tag(v___x_1577_) == 0)
{
lean_object* v___x_1579_; uint8_t v_isShared_1580_; uint8_t v_isSharedCheck_1584_; 
v_isSharedCheck_1584_ = !lean_is_exclusive(v___x_1577_);
if (v_isSharedCheck_1584_ == 0)
{
lean_object* v_unused_1585_; 
v_unused_1585_ = lean_ctor_get(v___x_1577_, 0);
lean_dec(v_unused_1585_);
v___x_1579_ = v___x_1577_;
v_isShared_1580_ = v_isSharedCheck_1584_;
goto v_resetjp_1578_;
}
else
{
lean_dec(v___x_1577_);
v___x_1579_ = lean_box(0);
v_isShared_1580_ = v_isSharedCheck_1584_;
goto v_resetjp_1578_;
}
v_resetjp_1578_:
{
lean_object* v___x_1582_; 
if (v_isShared_1580_ == 0)
{
lean_ctor_set(v___x_1579_, 0, v___x_1576_);
v___x_1582_ = v___x_1579_;
goto v_reusejp_1581_;
}
else
{
lean_object* v_reuseFailAlloc_1583_; 
v_reuseFailAlloc_1583_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1583_, 0, v___x_1576_);
v___x_1582_ = v_reuseFailAlloc_1583_;
goto v_reusejp_1581_;
}
v_reusejp_1581_:
{
return v___x_1582_;
}
}
}
else
{
return v___x_1577_;
}
}
}
else
{
lean_object* v___x_1586_; lean_object* v___x_1587_; lean_object* v___x_1588_; lean_object* v___x_1589_; lean_object* v_pi_1590_; lean_object* v___x_1591_; lean_object* v___x_1592_; lean_object* v___x_1593_; lean_object* v_snd_1594_; lean_object* v_snd_1595_; lean_object* v_fst_1596_; lean_object* v_fst_1597_; lean_object* v_fst_1598_; lean_object* v_snd_1599_; lean_object* v___x_1600_; lean_object* v___x_1601_; lean_object* v___x_1602_; 
lean_dec(v___x_1494_);
v___x_1586_ = lean_unsigned_to_nat(1u);
v___x_1587_ = l_List_get_x21Internal___redArg(v___x_1492_, v_args_1490_, v___x_1586_);
v___x_1588_ = lean_string_utf8_byte_size(v___x_1587_);
v___x_1589_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1589_, 0, v___x_1587_);
lean_ctor_set(v___x_1589_, 1, v_nb_1493_);
lean_ctor_set(v___x_1589_, 2, v___x_1588_);
v_pi_1590_ = l_String_Slice_toNat_x21(v___x_1589_);
lean_dec_ref_known(v___x_1589_, 3);
v___x_1591_ = lp_erdos883_Erdos883_Asym_plateaus;
v___x_1592_ = lean_obj_once(&l_main___closed__6, &l_main___closed__6_once, _init_l_main___closed__6);
lean_inc(v_pi_1590_);
v___x_1593_ = l_List_getD___redArg(v___x_1591_, v_pi_1590_, v___x_1592_);
v_snd_1594_ = lean_ctor_get(v___x_1593_, 1);
lean_inc(v_snd_1594_);
v_snd_1595_ = lean_ctor_get(v_snd_1594_, 1);
lean_inc(v_snd_1595_);
v_fst_1596_ = lean_ctor_get(v___x_1593_, 0);
lean_inc(v_fst_1596_);
lean_dec(v___x_1593_);
v_fst_1597_ = lean_ctor_get(v_snd_1594_, 0);
lean_inc(v_fst_1597_);
lean_dec(v_snd_1594_);
v_fst_1598_ = lean_ctor_get(v_snd_1595_, 0);
lean_inc(v_fst_1598_);
v_snd_1599_ = lean_ctor_get(v_snd_1595_, 1);
lean_inc(v_snd_1599_);
lean_dec(v_snd_1595_);
v___x_1600_ = lean_unsigned_to_nat(2u);
v___x_1601_ = l_List_get_x21Internal___redArg(v___x_1492_, v_args_1490_, v___x_1600_);
v___x_1602_ = l_IO_FS_lines(v___x_1601_);
lean_dec(v___x_1601_);
if (lean_obj_tag(v___x_1602_) == 0)
{
lean_object* v_a_1603_; lean_object* v___x_1604_; lean_object* v___x_1605_; lean_object* v___x_1606_; lean_object* v___x_1607_; lean_object* v___x_1608_; lean_object* v___x_1609_; lean_object* v___x_1610_; lean_object* v___x_1611_; lean_object* v___x_1612_; lean_object* v___x_1613_; lean_object* v___x_1614_; size_t v_sz_1615_; size_t v___x_1616_; lean_object* v___x_1617_; 
v_a_1603_ = lean_ctor_get(v___x_1602_, 0);
lean_inc(v_a_1603_);
lean_dec_ref_known(v___x_1602_, 1);
v___x_1604_ = lean_unsigned_to_nat(3u);
v___x_1605_ = l_List_get_x21Internal___redArg(v___x_1492_, v_args_1490_, v___x_1604_);
v___x_1606_ = lean_string_utf8_byte_size(v___x_1605_);
v___x_1607_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1607_, 0, v___x_1605_);
lean_ctor_set(v___x_1607_, 1, v_nb_1493_);
lean_ctor_set(v___x_1607_, 2, v___x_1606_);
v___x_1608_ = l_String_Slice_toNat_x21(v___x_1607_);
lean_dec_ref_known(v___x_1607_, 3);
v___x_1609_ = lean_unsigned_to_nat(4u);
v___x_1610_ = l_List_get_x21Internal___redArg(v___x_1492_, v_args_1490_, v___x_1609_);
lean_dec(v_args_1490_);
v___x_1611_ = lean_string_utf8_byte_size(v___x_1610_);
v___x_1612_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1612_, 0, v___x_1610_);
lean_ctor_set(v___x_1612_, 1, v_nb_1493_);
lean_ctor_set(v___x_1612_, 2, v___x_1611_);
v___x_1613_ = l_String_Slice_toNat_x21(v___x_1612_);
lean_dec_ref_known(v___x_1612_, 3);
v___x_1614_ = lean_box(0);
v_sz_1615_ = lean_array_size(v_a_1603_);
v___x_1616_ = ((size_t)0ULL);
v___x_1617_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__7(v___x_1608_, v___x_1613_, v_pi_1590_, v_fst_1596_, v_fst_1597_, v_fst_1598_, v_snd_1599_, v_a_1603_, v_sz_1615_, v___x_1616_, v___x_1614_);
lean_dec(v_a_1603_);
lean_dec(v___x_1613_);
lean_dec(v___x_1608_);
if (lean_obj_tag(v___x_1617_) == 0)
{
lean_object* v___x_1619_; uint8_t v_isShared_1620_; uint8_t v_isSharedCheck_1624_; 
v_isSharedCheck_1624_ = !lean_is_exclusive(v___x_1617_);
if (v_isSharedCheck_1624_ == 0)
{
lean_object* v_unused_1625_; 
v_unused_1625_ = lean_ctor_get(v___x_1617_, 0);
lean_dec(v_unused_1625_);
v___x_1619_ = v___x_1617_;
v_isShared_1620_ = v_isSharedCheck_1624_;
goto v_resetjp_1618_;
}
else
{
lean_dec(v___x_1617_);
v___x_1619_ = lean_box(0);
v_isShared_1620_ = v_isSharedCheck_1624_;
goto v_resetjp_1618_;
}
v_resetjp_1618_:
{
lean_object* v___x_1622_; 
if (v_isShared_1620_ == 0)
{
lean_ctor_set(v___x_1619_, 0, v___x_1614_);
v___x_1622_ = v___x_1619_;
goto v_reusejp_1621_;
}
else
{
lean_object* v_reuseFailAlloc_1623_; 
v_reuseFailAlloc_1623_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1623_, 0, v___x_1614_);
v___x_1622_ = v_reuseFailAlloc_1623_;
goto v_reusejp_1621_;
}
v_reusejp_1621_:
{
return v___x_1622_;
}
}
}
else
{
return v___x_1617_;
}
}
else
{
lean_object* v_a_1626_; lean_object* v___x_1628_; uint8_t v_isShared_1629_; uint8_t v_isSharedCheck_1633_; 
lean_dec(v_snd_1599_);
lean_dec(v_fst_1598_);
lean_dec(v_fst_1597_);
lean_dec(v_fst_1596_);
lean_dec(v_pi_1590_);
lean_dec(v_args_1490_);
v_a_1626_ = lean_ctor_get(v___x_1602_, 0);
v_isSharedCheck_1633_ = !lean_is_exclusive(v___x_1602_);
if (v_isSharedCheck_1633_ == 0)
{
v___x_1628_ = v___x_1602_;
v_isShared_1629_ = v_isSharedCheck_1633_;
goto v_resetjp_1627_;
}
else
{
lean_inc(v_a_1626_);
lean_dec(v___x_1602_);
v___x_1628_ = lean_box(0);
v_isShared_1629_ = v_isSharedCheck_1633_;
goto v_resetjp_1627_;
}
v_resetjp_1627_:
{
lean_object* v___x_1631_; 
if (v_isShared_1629_ == 0)
{
v___x_1631_ = v___x_1628_;
goto v_reusejp_1630_;
}
else
{
lean_object* v_reuseFailAlloc_1632_; 
v_reuseFailAlloc_1632_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1632_, 0, v_a_1626_);
v___x_1631_ = v_reuseFailAlloc_1632_;
goto v_reusejp_1630_;
}
v_reusejp_1630_:
{
return v___x_1631_;
}
}
}
}
}
else
{
lean_object* v___x_1634_; lean_object* v___x_1635_; lean_object* v___x_1636_; lean_object* v___x_1637_; lean_object* v_pi_1638_; lean_object* v___x_1639_; lean_object* v___x_1640_; lean_object* v___x_1641_; lean_object* v_snd_1642_; lean_object* v_snd_1643_; lean_object* v_fst_1644_; lean_object* v_fst_1645_; lean_object* v_fst_1646_; lean_object* v_snd_1647_; lean_object* v___x_1648_; lean_object* v___x_1649_; lean_object* v___x_1650_; 
lean_dec(v___x_1494_);
v___x_1634_ = lean_unsigned_to_nat(1u);
v___x_1635_ = l_List_get_x21Internal___redArg(v___x_1492_, v_args_1490_, v___x_1634_);
v___x_1636_ = lean_string_utf8_byte_size(v___x_1635_);
v___x_1637_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1637_, 0, v___x_1635_);
lean_ctor_set(v___x_1637_, 1, v_nb_1493_);
lean_ctor_set(v___x_1637_, 2, v___x_1636_);
v_pi_1638_ = l_String_Slice_toNat_x21(v___x_1637_);
lean_dec_ref_known(v___x_1637_, 3);
v___x_1639_ = lp_erdos883_Erdos883_Asym_plateaus;
v___x_1640_ = lean_obj_once(&l_main___closed__6, &l_main___closed__6_once, _init_l_main___closed__6);
lean_inc(v_pi_1638_);
v___x_1641_ = l_List_getD___redArg(v___x_1639_, v_pi_1638_, v___x_1640_);
v_snd_1642_ = lean_ctor_get(v___x_1641_, 1);
lean_inc(v_snd_1642_);
v_snd_1643_ = lean_ctor_get(v_snd_1642_, 1);
lean_inc(v_snd_1643_);
v_fst_1644_ = lean_ctor_get(v___x_1641_, 0);
lean_inc(v_fst_1644_);
lean_dec(v___x_1641_);
v_fst_1645_ = lean_ctor_get(v_snd_1642_, 0);
lean_inc(v_fst_1645_);
lean_dec(v_snd_1642_);
v_fst_1646_ = lean_ctor_get(v_snd_1643_, 0);
lean_inc(v_fst_1646_);
v_snd_1647_ = lean_ctor_get(v_snd_1643_, 1);
lean_inc(v_snd_1647_);
lean_dec(v_snd_1643_);
v___x_1648_ = lean_unsigned_to_nat(2u);
v___x_1649_ = l_List_get_x21Internal___redArg(v___x_1492_, v_args_1490_, v___x_1648_);
v___x_1650_ = l_IO_FS_lines(v___x_1649_);
lean_dec(v___x_1649_);
if (lean_obj_tag(v___x_1650_) == 0)
{
lean_object* v_a_1651_; lean_object* v___x_1652_; lean_object* v___x_1653_; lean_object* v___x_1654_; lean_object* v___x_1655_; lean_object* v___x_1656_; lean_object* v___x_1657_; lean_object* v___x_1658_; lean_object* v___x_1659_; lean_object* v___x_1660_; lean_object* v___x_1661_; lean_object* v___x_1662_; size_t v_sz_1663_; size_t v___x_1664_; lean_object* v___x_1665_; 
v_a_1651_ = lean_ctor_get(v___x_1650_, 0);
lean_inc(v_a_1651_);
lean_dec_ref_known(v___x_1650_, 1);
v___x_1652_ = lean_unsigned_to_nat(3u);
v___x_1653_ = l_List_get_x21Internal___redArg(v___x_1492_, v_args_1490_, v___x_1652_);
v___x_1654_ = lean_string_utf8_byte_size(v___x_1653_);
v___x_1655_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1655_, 0, v___x_1653_);
lean_ctor_set(v___x_1655_, 1, v_nb_1493_);
lean_ctor_set(v___x_1655_, 2, v___x_1654_);
v___x_1656_ = l_String_Slice_toNat_x21(v___x_1655_);
lean_dec_ref_known(v___x_1655_, 3);
v___x_1657_ = lean_unsigned_to_nat(4u);
v___x_1658_ = l_List_get_x21Internal___redArg(v___x_1492_, v_args_1490_, v___x_1657_);
lean_dec(v_args_1490_);
v___x_1659_ = lean_string_utf8_byte_size(v___x_1658_);
v___x_1660_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_1660_, 0, v___x_1658_);
lean_ctor_set(v___x_1660_, 1, v_nb_1493_);
lean_ctor_set(v___x_1660_, 2, v___x_1659_);
v___x_1661_ = l_String_Slice_toNat_x21(v___x_1660_);
lean_dec_ref_known(v___x_1660_, 3);
v___x_1662_ = lean_box(0);
v_sz_1663_ = lean_array_size(v_a_1651_);
v___x_1664_ = ((size_t)0ULL);
v___x_1665_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__8(v___x_1656_, v___x_1661_, v_pi_1638_, v_fst_1645_, v_fst_1644_, v_snd_1647_, v_fst_1646_, v_a_1651_, v_sz_1663_, v___x_1664_, v___x_1662_);
lean_dec(v_a_1651_);
lean_dec(v___x_1661_);
lean_dec(v___x_1656_);
if (lean_obj_tag(v___x_1665_) == 0)
{
lean_object* v___x_1667_; uint8_t v_isShared_1668_; uint8_t v_isSharedCheck_1672_; 
v_isSharedCheck_1672_ = !lean_is_exclusive(v___x_1665_);
if (v_isSharedCheck_1672_ == 0)
{
lean_object* v_unused_1673_; 
v_unused_1673_ = lean_ctor_get(v___x_1665_, 0);
lean_dec(v_unused_1673_);
v___x_1667_ = v___x_1665_;
v_isShared_1668_ = v_isSharedCheck_1672_;
goto v_resetjp_1666_;
}
else
{
lean_dec(v___x_1665_);
v___x_1667_ = lean_box(0);
v_isShared_1668_ = v_isSharedCheck_1672_;
goto v_resetjp_1666_;
}
v_resetjp_1666_:
{
lean_object* v___x_1670_; 
if (v_isShared_1668_ == 0)
{
lean_ctor_set(v___x_1667_, 0, v___x_1662_);
v___x_1670_ = v___x_1667_;
goto v_reusejp_1669_;
}
else
{
lean_object* v_reuseFailAlloc_1671_; 
v_reuseFailAlloc_1671_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1671_, 0, v___x_1662_);
v___x_1670_ = v_reuseFailAlloc_1671_;
goto v_reusejp_1669_;
}
v_reusejp_1669_:
{
return v___x_1670_;
}
}
}
else
{
return v___x_1665_;
}
}
else
{
lean_object* v_a_1674_; lean_object* v___x_1676_; uint8_t v_isShared_1677_; uint8_t v_isSharedCheck_1681_; 
lean_dec(v_snd_1647_);
lean_dec(v_fst_1646_);
lean_dec(v_fst_1645_);
lean_dec(v_fst_1644_);
lean_dec(v_pi_1638_);
lean_dec(v_args_1490_);
v_a_1674_ = lean_ctor_get(v___x_1650_, 0);
v_isSharedCheck_1681_ = !lean_is_exclusive(v___x_1650_);
if (v_isSharedCheck_1681_ == 0)
{
v___x_1676_ = v___x_1650_;
v_isShared_1677_ = v_isSharedCheck_1681_;
goto v_resetjp_1675_;
}
else
{
lean_inc(v_a_1674_);
lean_dec(v___x_1650_);
v___x_1676_ = lean_box(0);
v_isShared_1677_ = v_isSharedCheck_1681_;
goto v_resetjp_1675_;
}
v_resetjp_1675_:
{
lean_object* v___x_1679_; 
if (v_isShared_1677_ == 0)
{
v___x_1679_ = v___x_1676_;
goto v_reusejp_1678_;
}
else
{
lean_object* v_reuseFailAlloc_1680_; 
v_reuseFailAlloc_1680_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1680_, 0, v_a_1674_);
v___x_1679_ = v_reuseFailAlloc_1680_;
goto v_reusejp_1678_;
}
v_reusejp_1678_:
{
return v___x_1679_;
}
}
}
}
}
else
{
lean_object* v___x_1682_; lean_object* v___x_1683_; 
lean_dec(v___x_1494_);
lean_dec(v_args_1490_);
v___x_1682_ = lean_obj_once(&l_main___closed__12, &l_main___closed__12_once, _init_l_main___closed__12);
v___x_1683_ = lp_batteries_IO_println___at___00Batteries_Tactic_Lint_lintCore_spec__3(v___x_1682_);
if (lean_obj_tag(v___x_1683_) == 0)
{
lean_object* v___x_1684_; lean_object* v___x_1685_; 
lean_dec_ref_known(v___x_1683_, 1);
v___x_1684_ = lean_obj_once(&l_main___closed__13, &l_main___closed__13_once, _init_l_main___closed__13);
v___x_1685_ = lp_batteries_IO_println___at___00Batteries_Tactic_Lint_lintCore_spec__3(v___x_1684_);
if (lean_obj_tag(v___x_1685_) == 0)
{
lean_object* v___x_1686_; lean_object* v___x_1687_; 
lean_dec_ref_known(v___x_1685_, 1);
v___x_1686_ = lean_obj_once(&l_main___closed__16, &l_main___closed__16_once, _init_l_main___closed__16);
v___x_1687_ = lp_batteries_IO_println___at___00Batteries_Tactic_Lint_lintCore_spec__3(v___x_1686_);
if (lean_obj_tag(v___x_1687_) == 0)
{
lean_object* v___x_1688_; lean_object* v___x_1689_; 
lean_dec_ref_known(v___x_1687_, 1);
v___x_1688_ = lean_obj_once(&l_main___closed__19, &l_main___closed__19_once, _init_l_main___closed__19);
v___x_1689_ = lp_batteries_IO_println___at___00Batteries_Tactic_Lint_lintCore_spec__3(v___x_1688_);
if (lean_obj_tag(v___x_1689_) == 0)
{
lean_object* v___x_1691_; uint8_t v_isShared_1692_; uint8_t v_isSharedCheck_1697_; 
v_isSharedCheck_1697_ = !lean_is_exclusive(v___x_1689_);
if (v_isSharedCheck_1697_ == 0)
{
lean_object* v_unused_1698_; 
v_unused_1698_ = lean_ctor_get(v___x_1689_, 0);
lean_dec(v_unused_1698_);
v___x_1691_ = v___x_1689_;
v_isShared_1692_ = v_isSharedCheck_1697_;
goto v_resetjp_1690_;
}
else
{
lean_dec(v___x_1689_);
v___x_1691_ = lean_box(0);
v_isShared_1692_ = v_isSharedCheck_1697_;
goto v_resetjp_1690_;
}
v_resetjp_1690_:
{
lean_object* v___x_1693_; lean_object* v___x_1695_; 
v___x_1693_ = lean_box(0);
if (v_isShared_1692_ == 0)
{
lean_ctor_set(v___x_1691_, 0, v___x_1693_);
v___x_1695_ = v___x_1691_;
goto v_reusejp_1694_;
}
else
{
lean_object* v_reuseFailAlloc_1696_; 
v_reuseFailAlloc_1696_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_1696_, 0, v___x_1693_);
v___x_1695_ = v_reuseFailAlloc_1696_;
goto v_reusejp_1694_;
}
v_reusejp_1694_:
{
return v___x_1695_;
}
}
}
else
{
return v___x_1689_;
}
}
else
{
return v___x_1687_;
}
}
else
{
return v___x_1685_;
}
}
else
{
return v___x_1683_;
}
}
}
}
LEAN_EXPORT lean_object* l_main___boxed(lean_object* v_args_1699_, lean_object* v_a_1700_){
_start:
{
lean_object* v_res_1701_; 
v_res_1701_ = _lean_main(v_args_1699_);
return v_res_1701_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00main_spec__0(lean_object* v_fst_1702_, lean_object* v_fst_1703_, lean_object* v_fst_1704_, lean_object* v_snd_1705_, lean_object* v_a_1706_, lean_object* v_as_1707_, lean_object* v_as_x27_1708_, lean_object* v_b_1709_, lean_object* v_a_1710_){
_start:
{
lean_object* v___x_1712_; 
v___x_1712_ = l_List_forIn_x27_loop___at___00main_spec__0___redArg(v_fst_1702_, v_fst_1703_, v_fst_1704_, v_snd_1705_, v_a_1706_, v_as_x27_1708_, v_b_1709_);
return v___x_1712_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00main_spec__0___boxed(lean_object* v_fst_1713_, lean_object* v_fst_1714_, lean_object* v_fst_1715_, lean_object* v_snd_1716_, lean_object* v_a_1717_, lean_object* v_as_1718_, lean_object* v_as_x27_1719_, lean_object* v_b_1720_, lean_object* v_a_1721_, lean_object* v___y_1722_){
_start:
{
lean_object* v_res_1723_; 
v_res_1723_ = l_List_forIn_x27_loop___at___00main_spec__0(v_fst_1713_, v_fst_1714_, v_fst_1715_, v_snd_1716_, v_a_1717_, v_as_1718_, v_as_x27_1719_, v_b_1720_, v_a_1721_);
lean_dec(v_as_x27_1719_);
lean_dec(v_as_1718_);
return v_res_1723_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00main_spec__1(lean_object* v_fst_1724_, lean_object* v_fst_1725_, lean_object* v_fst_1726_, lean_object* v_snd_1727_, lean_object* v_a_1728_, lean_object* v___x_1729_, lean_object* v_as_1730_, lean_object* v_as_x27_1731_, uint8_t v_b_1732_, lean_object* v_a_1733_){
_start:
{
lean_object* v___x_1735_; 
v___x_1735_ = l_List_forIn_x27_loop___at___00main_spec__1___redArg(v_fst_1724_, v_fst_1725_, v_fst_1726_, v_snd_1727_, v_a_1728_, v___x_1729_, v_as_x27_1731_, v_b_1732_);
return v___x_1735_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00main_spec__1___boxed(lean_object* v_fst_1736_, lean_object* v_fst_1737_, lean_object* v_fst_1738_, lean_object* v_snd_1739_, lean_object* v_a_1740_, lean_object* v___x_1741_, lean_object* v_as_1742_, lean_object* v_as_x27_1743_, lean_object* v_b_1744_, lean_object* v_a_1745_, lean_object* v___y_1746_){
_start:
{
uint8_t v_b_boxed_1747_; lean_object* v_res_1748_; 
v_b_boxed_1747_ = lean_unbox(v_b_1744_);
v_res_1748_ = l_List_forIn_x27_loop___at___00main_spec__1(v_fst_1736_, v_fst_1737_, v_fst_1738_, v_snd_1739_, v_a_1740_, v___x_1741_, v_as_1742_, v_as_x27_1743_, v_b_boxed_1747_, v_a_1745_);
lean_dec(v_as_x27_1743_);
lean_dec(v_as_1742_);
return v_res_1748_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00main_spec__2(lean_object* v_pi_1749_, lean_object* v_fst_1750_, lean_object* v_fst_1751_, lean_object* v_fst_1752_, lean_object* v_snd_1753_, lean_object* v_mode_1754_, lean_object* v_as_1755_, lean_object* v_as_x27_1756_, lean_object* v_b_1757_, lean_object* v_a_1758_){
_start:
{
lean_object* v___x_1760_; 
v___x_1760_ = l_List_forIn_x27_loop___at___00main_spec__2___redArg(v_pi_1749_, v_fst_1750_, v_fst_1751_, v_fst_1752_, v_snd_1753_, v_mode_1754_, v_as_1755_, v_as_x27_1756_, v_b_1757_);
return v___x_1760_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00main_spec__2___boxed(lean_object* v_pi_1761_, lean_object* v_fst_1762_, lean_object* v_fst_1763_, lean_object* v_fst_1764_, lean_object* v_snd_1765_, lean_object* v_mode_1766_, lean_object* v_as_1767_, lean_object* v_as_x27_1768_, lean_object* v_b_1769_, lean_object* v_a_1770_, lean_object* v___y_1771_){
_start:
{
lean_object* v_res_1772_; 
v_res_1772_ = l_List_forIn_x27_loop___at___00main_spec__2(v_pi_1761_, v_fst_1762_, v_fst_1763_, v_fst_1764_, v_snd_1765_, v_mode_1766_, v_as_1767_, v_as_x27_1768_, v_b_1769_, v_a_1770_);
lean_dec(v_as_x27_1768_);
lean_dec(v_as_1767_);
lean_dec(v_mode_1766_);
return v_res_1772_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00main_spec__3(lean_object* v_fst_1773_, lean_object* v_fst_1774_, lean_object* v_a_1775_, lean_object* v_snd_1776_, lean_object* v_box_1777_, lean_object* v_as_1778_, lean_object* v_as_x27_1779_, lean_object* v_b_1780_, lean_object* v_a_1781_){
_start:
{
lean_object* v___x_1783_; 
v___x_1783_ = l_List_forIn_x27_loop___at___00main_spec__3___redArg(v_fst_1773_, v_fst_1774_, v_a_1775_, v_snd_1776_, v_box_1777_, v_as_x27_1779_, v_b_1780_);
return v___x_1783_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00main_spec__3___boxed(lean_object* v_fst_1784_, lean_object* v_fst_1785_, lean_object* v_a_1786_, lean_object* v_snd_1787_, lean_object* v_box_1788_, lean_object* v_as_1789_, lean_object* v_as_x27_1790_, lean_object* v_b_1791_, lean_object* v_a_1792_, lean_object* v___y_1793_){
_start:
{
lean_object* v_res_1794_; 
v_res_1794_ = l_List_forIn_x27_loop___at___00main_spec__3(v_fst_1784_, v_fst_1785_, v_a_1786_, v_snd_1787_, v_box_1788_, v_as_1789_, v_as_x27_1790_, v_b_1791_, v_a_1792_);
lean_dec(v_as_x27_1790_);
lean_dec(v_as_1789_);
return v_res_1794_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00main_spec__4(lean_object* v_fst_1795_, lean_object* v_fst_1796_, lean_object* v_snd_1797_, lean_object* v_box_1798_, lean_object* v_fst_1799_, lean_object* v_as_1800_, lean_object* v_as_x27_1801_, lean_object* v_b_1802_, lean_object* v_a_1803_){
_start:
{
lean_object* v___x_1805_; 
v___x_1805_ = l_List_forIn_x27_loop___at___00main_spec__4___redArg(v_fst_1795_, v_fst_1796_, v_snd_1797_, v_box_1798_, v_fst_1799_, v_as_x27_1801_, v_b_1802_);
return v___x_1805_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00main_spec__4___boxed(lean_object* v_fst_1806_, lean_object* v_fst_1807_, lean_object* v_snd_1808_, lean_object* v_box_1809_, lean_object* v_fst_1810_, lean_object* v_as_1811_, lean_object* v_as_x27_1812_, lean_object* v_b_1813_, lean_object* v_a_1814_, lean_object* v___y_1815_){
_start:
{
lean_object* v_res_1816_; 
v_res_1816_ = l_List_forIn_x27_loop___at___00main_spec__4(v_fst_1806_, v_fst_1807_, v_snd_1808_, v_box_1809_, v_fst_1810_, v_as_1811_, v_as_x27_1812_, v_b_1813_, v_a_1814_);
lean_dec(v_as_x27_1812_);
lean_dec(v_as_1811_);
return v_res_1816_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00main_spec__5(lean_object* v_fst_1817_, lean_object* v_fst_1818_, lean_object* v_snd_1819_, lean_object* v___x_1820_, uint8_t v___y_1821_, lean_object* v___x_1822_, lean_object* v___x_1823_, lean_object* v_fst_1824_, lean_object* v___x_1825_, lean_object* v___x_1826_, lean_object* v___x_1827_, lean_object* v_as_1828_, lean_object* v_as_x27_1829_, uint8_t v_b_1830_, lean_object* v_a_1831_){
_start:
{
lean_object* v___x_1833_; 
v___x_1833_ = l_List_forIn_x27_loop___at___00main_spec__5___redArg(v_fst_1817_, v_fst_1818_, v_snd_1819_, v___x_1820_, v___y_1821_, v___x_1822_, v___x_1823_, v_fst_1824_, v___x_1825_, v___x_1826_, v___x_1827_, v_as_x27_1829_, v_b_1830_);
return v___x_1833_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00main_spec__5___boxed(lean_object* v_fst_1834_, lean_object* v_fst_1835_, lean_object* v_snd_1836_, lean_object* v___x_1837_, lean_object* v___y_1838_, lean_object* v___x_1839_, lean_object* v___x_1840_, lean_object* v_fst_1841_, lean_object* v___x_1842_, lean_object* v___x_1843_, lean_object* v___x_1844_, lean_object* v_as_1845_, lean_object* v_as_x27_1846_, lean_object* v_b_1847_, lean_object* v_a_1848_, lean_object* v___y_1849_){
_start:
{
uint8_t v___y_18190__boxed_1850_; uint8_t v_b_boxed_1851_; lean_object* v_res_1852_; 
v___y_18190__boxed_1850_ = lean_unbox(v___y_1838_);
v_b_boxed_1851_ = lean_unbox(v_b_1847_);
v_res_1852_ = l_List_forIn_x27_loop___at___00main_spec__5(v_fst_1834_, v_fst_1835_, v_snd_1836_, v___x_1837_, v___y_18190__boxed_1850_, v___x_1839_, v___x_1840_, v_fst_1841_, v___x_1842_, v___x_1843_, v___x_1844_, v_as_1845_, v_as_x27_1846_, v_b_boxed_1851_, v_a_1848_);
lean_dec(v_as_x27_1846_);
lean_dec(v_as_1845_);
lean_dec_ref(v___x_1844_);
lean_dec_ref(v___x_1840_);
return v_res_1852_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00main_spec__6(lean_object* v_fst_1853_, lean_object* v_fst_1854_, lean_object* v_fst_1855_, lean_object* v_snd_1856_, lean_object* v___x_1857_, lean_object* v___x_1858_, lean_object* v___x_1859_, lean_object* v_as_1860_, lean_object* v_as_x27_1861_, uint8_t v_b_1862_, lean_object* v_a_1863_){
_start:
{
lean_object* v___x_1865_; 
v___x_1865_ = l_List_forIn_x27_loop___at___00main_spec__6___redArg(v_fst_1853_, v_fst_1854_, v_fst_1855_, v_snd_1856_, v___x_1857_, v___x_1858_, v___x_1859_, v_as_x27_1861_, v_b_1862_);
return v___x_1865_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00main_spec__6___boxed(lean_object* v_fst_1866_, lean_object* v_fst_1867_, lean_object* v_fst_1868_, lean_object* v_snd_1869_, lean_object* v___x_1870_, lean_object* v___x_1871_, lean_object* v___x_1872_, lean_object* v_as_1873_, lean_object* v_as_x27_1874_, lean_object* v_b_1875_, lean_object* v_a_1876_, lean_object* v___y_1877_){
_start:
{
uint8_t v_b_boxed_1878_; lean_object* v_res_1879_; 
v_b_boxed_1878_ = lean_unbox(v_b_1875_);
v_res_1879_ = l_List_forIn_x27_loop___at___00main_spec__6(v_fst_1866_, v_fst_1867_, v_fst_1868_, v_snd_1869_, v___x_1870_, v___x_1871_, v___x_1872_, v_as_1873_, v_as_x27_1874_, v_b_boxed_1878_, v_a_1876_);
lean_dec(v_as_x27_1874_);
lean_dec(v_as_1873_);
lean_dec_ref(v___x_1872_);
return v_res_1879_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00main_spec__2_spec__2(lean_object* v_pi_1880_, lean_object* v_mode_1881_, lean_object* v_fst_1882_, lean_object* v_fst_1883_, lean_object* v_fst_1884_, lean_object* v_snd_1885_, lean_object* v_as_1886_, lean_object* v_as_x27_1887_, lean_object* v_b_1888_, lean_object* v_a_1889_){
_start:
{
lean_object* v___x_1891_; 
v___x_1891_ = l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00main_spec__2_spec__2___redArg(v_pi_1880_, v_mode_1881_, v_fst_1882_, v_fst_1883_, v_fst_1884_, v_snd_1885_, v_as_x27_1887_, v_b_1888_);
return v___x_1891_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00main_spec__2_spec__2___boxed(lean_object* v_pi_1892_, lean_object* v_mode_1893_, lean_object* v_fst_1894_, lean_object* v_fst_1895_, lean_object* v_fst_1896_, lean_object* v_snd_1897_, lean_object* v_as_1898_, lean_object* v_as_x27_1899_, lean_object* v_b_1900_, lean_object* v_a_1901_, lean_object* v___y_1902_){
_start:
{
lean_object* v_res_1903_; 
v_res_1903_ = l_List_forIn_x27_loop___at___00List_forIn_x27_loop___at___00main_spec__2_spec__2(v_pi_1892_, v_mode_1893_, v_fst_1894_, v_fst_1895_, v_fst_1896_, v_snd_1897_, v_as_1898_, v_as_x27_1899_, v_b_1900_, v_a_1901_);
lean_dec(v_as_x27_1899_);
lean_dec(v_as_1898_);
lean_dec(v_mode_1893_);
return v_res_1903_;
}
}
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_erdos883_Erdos883_AsymSpec(uint8_t builtin);
void lean_initialize();
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_BoxEval(uint8_t builtin) {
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
res = initialize_erdos883_Erdos883_AsymSpec(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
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
  res = initialize_BoxEval(1 /* builtin */);
  lean_io_mark_end_initialization();
  if (lean_io_result_is_ok(res)) {
    lean_dec_ref(res);
    lean_init_task_manager();
    res = lean_run_main(&run_main, argc, argv);
  }
  lean_finalize_task_manager();
  if (lean_io_result_is_ok(res)) {
    int ret = 0;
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
