// Lean compiler output
// Module: KEval
// Imports: public import Init public meta import Init public import Erdos883.AsymSpec public import Erdos883.AsymBoxCertP0 public import Erdos883.AsymBoxCertP1 public import Erdos883.AsymBoxCertP2 public import Erdos883.AsymBoxCertP3 public import Erdos883.AsymBoxCertP4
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
extern lean_object* lp_erdos883_Erdos883_AsymBoxCert_TT2;
extern lean_object* lp_erdos883_Erdos883_AsymBoxCert_TU2;
lean_object* lp_mathlib_Nat_cast___at___00Mathlib_Tactic_Linarith_SimplexAlgorithm_postprocess_spec__0(lean_object*);
extern lean_object* lp_erdos883_Erdos883_AsymBoxCert_TT0;
extern lean_object* lp_erdos883_Erdos883_AsymBoxCert_TU0;
lean_object* lean_array_to_list(lean_object*);
extern lean_object* lp_erdos883_Erdos883_Asym_Box_options;
lean_object* l_List_reverse___redArg(lean_object*);
lean_object* l_List_foldl___at___00Array_appendList_spec__0___redArg(lean_object*, lean_object*);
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
lean_object* lp_erdos883_Erdos883_AsymBoxCert_gbox(lean_object*, lean_object*, lean_object*);
uint8_t lp_erdos883_Erdos883_AsymBoxCert_oneOK(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_instDecidableEqRat_decEq(lean_object*, lean_object*);
lean_object* l_Nat_reprFast(lean_object*);
lean_object* lean_string_append(lean_object*, lean_object*);
double l_Float_ofInt(lean_object*);
double lean_float_of_nat(lean_object*);
double lean_float_div(double, double);
lean_object* lean_float_to_string(double);
lean_object* lp_batteries_IO_println___at___00Batteries_Tactic_Lint_lintCore_spec__3(lean_object*);
lean_object* lp_erdos883_Erdos883_AsymBoxCert_mdlF(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Rat_div(lean_object*, lean_object*);
lean_object* l_Rat_mul(lean_object*, lean_object*);
lean_object* lp_erdos883_Erdos883_Asym_Box_boxpar(lean_object*);
lean_object* lp_erdos883_Erdos883_Mid_buildExplicit(lean_object*, lean_object*, uint8_t, lean_object*, uint8_t);
lean_object* lp_erdos883_Erdos883_Mid_fastSlack(lean_object*, lean_object*, lean_object*);
lean_object* l_Rat_sub(lean_object*, lean_object*);
uint8_t lp_erdos883_Erdos883_Asym_Box_isStrip(lean_object*);
uint8_t lean_string_dec_eq(lean_object*, lean_object*);
lean_object* lean_mk_empty_array_with_capacity(lean_object*);
lean_object* l_List_get_x21Internal___redArg(lean_object*, lean_object*, lean_object*);
extern lean_object* lp_erdos883_Erdos883_AsymBoxCert_TT1;
extern lean_object* lp_erdos883_Erdos883_AsymBoxCert_TU1;
extern lean_object* lp_erdos883_Erdos883_AsymBoxCert_KP1;
extern lean_object* lp_erdos883_Erdos883_AsymBoxCert_TT3;
extern lean_object* lp_erdos883_Erdos883_AsymBoxCert_TU3;
extern lean_object* lp_erdos883_Erdos883_AsymBoxCert_KP2;
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
extern lean_object* lp_erdos883_Erdos883_AsymBoxCert_TT4;
extern lean_object* lp_erdos883_Erdos883_AsymBoxCert_TU4;
extern lean_object* lp_erdos883_Erdos883_AsymBoxCert_KP4;
extern lean_object* lp_erdos883_Erdos883_AsymBoxCert_KP3;
extern lean_object* lp_erdos883_Erdos883_AsymBoxCert_KP0;
extern lean_object* lp_erdos883_Erdos883_Asym_plateaus;
extern lean_object* lp_erdos883_Erdos883_Asym_K1;
lean_object* l_List_getD___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_IO_FS_lines(lean_object*);
size_t lean_array_size(lean_object*);
static lean_once_cell_t l_plat___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_plat___closed__0;
static lean_once_cell_t l_plat___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_plat___closed__1;
static lean_once_cell_t l_plat___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_plat___closed__2;
static lean_once_cell_t l_plat___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_plat___closed__3;
static lean_once_cell_t l_plat___closed__4_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_plat___closed__4;
static lean_once_cell_t l_plat___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_plat___closed__5;
static lean_once_cell_t l_plat___closed__6_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_plat___closed__6;
static lean_once_cell_t l_plat___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_plat___closed__7;
static lean_once_cell_t l_plat___closed__8_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_plat___closed__8;
static lean_once_cell_t l_plat___closed__9_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_plat___closed__9;
static lean_once_cell_t l_plat___closed__10_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_plat___closed__10;
static lean_once_cell_t l_plat___closed__11_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_plat___closed__11;
static lean_once_cell_t l_plat___closed__12_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_plat___closed__12;
static lean_once_cell_t l_plat___closed__13_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_plat___closed__13;
static lean_once_cell_t l_plat___closed__14_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_plat___closed__14;
static lean_once_cell_t l_plat___closed__15_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_plat___closed__15;
static lean_once_cell_t l_plat___closed__16_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_plat___closed__16;
static lean_once_cell_t l_plat___closed__17_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_plat___closed__17;
static lean_once_cell_t l_plat___closed__18_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_plat___closed__18;
static lean_once_cell_t l_plat___closed__19_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_plat___closed__19;
static lean_once_cell_t l_plat___closed__20_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_plat___closed__20;
static lean_once_cell_t l_plat___closed__21_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_plat___closed__21;
static lean_once_cell_t l_plat___closed__22_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_plat___closed__22;
static lean_once_cell_t l_plat___closed__23_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_plat___closed__23;
static lean_once_cell_t l_plat___closed__24_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_plat___closed__24;
static lean_once_cell_t l_plat___closed__25_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_plat___closed__25;
static lean_once_cell_t l_plat___closed__26_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_plat___closed__26;
static lean_once_cell_t l_plat___closed__27_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_plat___closed__27;
static lean_once_cell_t l_plat___closed__28_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_plat___closed__28;
static lean_once_cell_t l_plat___closed__29_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_plat___closed__29;
static lean_once_cell_t l_plat___closed__30_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_plat___closed__30;
LEAN_EXPORT lean_object* l_plat(lean_object*);
LEAN_EXPORT lean_object* l_plat___boxed(lean_object*);
static const lean_string_object l_kindStr___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "TU"};
static const lean_object* l_kindStr___closed__0 = (const lean_object*)&l_kindStr___closed__0_value;
static const lean_string_object l_kindStr___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 3, .m_capacity = 3, .m_length = 2, .m_data = "UU"};
static const lean_object* l_kindStr___closed__1 = (const lean_object*)&l_kindStr___closed__1_value;
LEAN_EXPORT lean_object* l_kindStr(uint8_t);
LEAN_EXPORT lean_object* l_kindStr___boxed(lean_object*);
LEAN_EXPORT double l_ratFloat(lean_object*);
LEAN_EXPORT lean_object* l_ratFloat___boxed(lean_object*);
static lean_once_cell_t l_fastGap___closed__0_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_fastGap___closed__0;
LEAN_EXPORT lean_object* l_fastGap(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_fastGap___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00main_spec__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00main_spec__1(lean_object*, lean_object*);
static const lean_string_object l_List_forIn_x27_loop___at___00main_spec__2___redArg___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = " "};
static const lean_object* l_List_forIn_x27_loop___at___00main_spec__2___redArg___closed__0 = (const lean_object*)&l_List_forIn_x27_loop___at___00main_spec__2___redArg___closed__0_value;
static const lean_string_object l_List_forIn_x27_loop___at___00main_spec__2___redArg___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 1, .m_capacity = 1, .m_length = 0, .m_data = ""};
static const lean_object* l_List_forIn_x27_loop___at___00main_spec__2___redArg___closed__1 = (const lean_object*)&l_List_forIn_x27_loop___at___00main_spec__2___redArg___closed__1_value;
static const lean_string_object l_List_forIn_x27_loop___at___00main_spec__2___redArg___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 10, .m_capacity = 10, .m_length = 9, .m_data = " fastgap "};
static const lean_object* l_List_forIn_x27_loop___at___00main_spec__2___redArg___closed__2 = (const lean_object*)&l_List_forIn_x27_loop___at___00main_spec__2___redArg___closed__2_value;
static const lean_string_object l_List_forIn_x27_loop___at___00main_spec__2___redArg___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 9, .m_capacity = 9, .m_length = 8, .m_data = " ladder "};
static const lean_object* l_List_forIn_x27_loop___at___00main_spec__2___redArg___closed__3 = (const lean_object*)&l_List_forIn_x27_loop___at___00main_spec__2___redArg___closed__3_value;
static const lean_string_object l_List_forIn_x27_loop___at___00main_spec__2___redArg___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = " OK "};
static const lean_object* l_List_forIn_x27_loop___at___00main_spec__2___redArg___closed__4 = (const lean_object*)&l_List_forIn_x27_loop___at___00main_spec__2___redArg___closed__4_value;
static lean_once_cell_t l_List_forIn_x27_loop___at___00main_spec__2___redArg___closed__5_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_List_forIn_x27_loop___at___00main_spec__2___redArg___closed__5;
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00main_spec__2___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00main_spec__2___redArg___boxed(lean_object**);
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__3___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = " KFAIL"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__3___closed__0 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__3___closed__0_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__3___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 2, .m_capacity = 2, .m_length = 1, .m_data = "1"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__3___closed__1 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__3___closed__1_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__3___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(400) << 1) | 1)),((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__3___closed__2 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__3___closed__2_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__3___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(200) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__3___closed__2_value)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__3___closed__3 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__3___closed__3_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__3___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(100) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__3___closed__3_value)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__3___closed__4 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__3___closed__4_value;
static const lean_ctor_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__3___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(50) << 1) | 1)),((lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__3___closed__4_value)}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__3___closed__5 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__3___closed__5_value;
static const lean_array_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__3___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_array_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 246}, .m_size = 0, .m_capacity = 0, .m_data = {}};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__3___closed__6 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__3___closed__6_value;
static lean_once_cell_t l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__3___closed__7_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__3___closed__7;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__3___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "kone"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__3___closed__8 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__3___closed__8_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__3___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = " hint "};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__3___closed__9 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__3___closed__9_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__3___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 6, .m_capacity = 6, .m_length = 5, .m_data = "false"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__3___closed__10 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__3___closed__10_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__3___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 5, .m_capacity = 5, .m_length = 4, .m_data = "true"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__3___closed__11 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__3___closed__11_value;
static const lean_string_object l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__3___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 7, .m_capacity = 7, .m_length = 6, .m_data = " STRIP"};
static const lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__3___closed__12 = (const lean_object*)&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__3___closed__12_value;
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__3(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, size_t, size_t, lean_object*);
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__3___boxed(lean_object**);
static const lean_string_object l_main___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = 0, .m_other = 0, .m_tag = 249}, .m_size = 17, .m_capacity = 17, .m_length = 16, .m_data = "PLATEAU MISMATCH"};
static const lean_object* l_main___closed__0 = (const lean_object*)&l_main___closed__0_value;
static lean_once_cell_t l_main___closed__1_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_main___closed__1;
static lean_once_cell_t l_main___closed__2_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_main___closed__2;
static lean_once_cell_t l_main___closed__3_once = LEAN_ONCE_CELL_INITIALIZER;
static lean_object* l_main___closed__3;
LEAN_EXPORT lean_object* _lean_main(lean_object*);
LEAN_EXPORT lean_object* l_main___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00main_spec__2(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, uint8_t, lean_object*);
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00main_spec__2___boxed(lean_object**);
static lean_object* _init_l_plat___closed__0(void){
_start:
{
lean_object* v___x_1_; lean_object* v___x_2_; 
v___x_1_ = lean_unsigned_to_nat(2048u);
v___x_2_ = lp_mathlib_Nat_cast___at___00Mathlib_Tactic_Linarith_SimplexAlgorithm_postprocess_spec__0(v___x_1_);
return v___x_2_;
}
}
static lean_object* _init_l_plat___closed__1(void){
_start:
{
lean_object* v___x_3_; lean_object* v___x_4_; 
v___x_3_ = lean_unsigned_to_nat(66u);
v___x_4_ = lp_mathlib_Nat_cast___at___00Mathlib_Tactic_Linarith_SimplexAlgorithm_postprocess_spec__0(v___x_3_);
return v___x_4_;
}
}
static lean_object* _init_l_plat___closed__2(void){
_start:
{
lean_object* v___x_5_; lean_object* v___x_6_; lean_object* v___x_7_; 
v___x_5_ = lp_erdos883_Erdos883_AsymBoxCert_TT4;
v___x_6_ = lp_erdos883_Erdos883_AsymBoxCert_TU4;
v___x_7_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_7_, 0, v___x_6_);
lean_ctor_set(v___x_7_, 1, v___x_5_);
return v___x_7_;
}
}
static lean_object* _init_l_plat___closed__3(void){
_start:
{
lean_object* v___x_8_; lean_object* v___x_9_; lean_object* v___x_10_; 
v___x_8_ = lean_obj_once(&l_plat___closed__2, &l_plat___closed__2_once, _init_l_plat___closed__2);
v___x_9_ = lean_obj_once(&l_plat___closed__1, &l_plat___closed__1_once, _init_l_plat___closed__1);
v___x_10_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_10_, 0, v___x_9_);
lean_ctor_set(v___x_10_, 1, v___x_8_);
return v___x_10_;
}
}
static lean_object* _init_l_plat___closed__4(void){
_start:
{
lean_object* v___x_11_; lean_object* v___x_12_; lean_object* v___x_13_; 
v___x_11_ = lean_obj_once(&l_plat___closed__3, &l_plat___closed__3_once, _init_l_plat___closed__3);
v___x_12_ = lean_obj_once(&l_plat___closed__0, &l_plat___closed__0_once, _init_l_plat___closed__0);
v___x_13_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_13_, 0, v___x_12_);
lean_ctor_set(v___x_13_, 1, v___x_11_);
return v___x_13_;
}
}
static lean_object* _init_l_plat___closed__5(void){
_start:
{
lean_object* v___x_14_; lean_object* v___x_15_; lean_object* v___x_16_; 
v___x_14_ = lean_obj_once(&l_plat___closed__4, &l_plat___closed__4_once, _init_l_plat___closed__4);
v___x_15_ = lean_unsigned_to_nat(7159295u);
v___x_16_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_16_, 0, v___x_15_);
lean_ctor_set(v___x_16_, 1, v___x_14_);
return v___x_16_;
}
}
static lean_object* _init_l_plat___closed__6(void){
_start:
{
lean_object* v___x_17_; lean_object* v___x_18_; lean_object* v___x_19_; 
v___x_17_ = lean_obj_once(&l_plat___closed__5, &l_plat___closed__5_once, _init_l_plat___closed__5);
v___x_18_ = lp_erdos883_Erdos883_AsymBoxCert_KP4;
v___x_19_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_19_, 0, v___x_18_);
lean_ctor_set(v___x_19_, 1, v___x_17_);
return v___x_19_;
}
}
static lean_object* _init_l_plat___closed__7(void){
_start:
{
lean_object* v___x_20_; lean_object* v___x_21_; 
v___x_20_ = lean_unsigned_to_nat(1024u);
v___x_21_ = lp_mathlib_Nat_cast___at___00Mathlib_Tactic_Linarith_SimplexAlgorithm_postprocess_spec__0(v___x_20_);
return v___x_21_;
}
}
static lean_object* _init_l_plat___closed__8(void){
_start:
{
lean_object* v___x_22_; lean_object* v___x_23_; lean_object* v___x_24_; 
v___x_22_ = lp_erdos883_Erdos883_AsymBoxCert_TT3;
v___x_23_ = lp_erdos883_Erdos883_AsymBoxCert_TU3;
v___x_24_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_24_, 0, v___x_23_);
lean_ctor_set(v___x_24_, 1, v___x_22_);
return v___x_24_;
}
}
static lean_object* _init_l_plat___closed__9(void){
_start:
{
lean_object* v___x_25_; lean_object* v___x_26_; lean_object* v___x_27_; 
v___x_25_ = lean_obj_once(&l_plat___closed__8, &l_plat___closed__8_once, _init_l_plat___closed__8);
v___x_26_ = lean_obj_once(&l_plat___closed__1, &l_plat___closed__1_once, _init_l_plat___closed__1);
v___x_27_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_27_, 0, v___x_26_);
lean_ctor_set(v___x_27_, 1, v___x_25_);
return v___x_27_;
}
}
static lean_object* _init_l_plat___closed__10(void){
_start:
{
lean_object* v___x_28_; lean_object* v___x_29_; lean_object* v___x_30_; 
v___x_28_ = lean_obj_once(&l_plat___closed__9, &l_plat___closed__9_once, _init_l_plat___closed__9);
v___x_29_ = lean_obj_once(&l_plat___closed__7, &l_plat___closed__7_once, _init_l_plat___closed__7);
v___x_30_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_30_, 0, v___x_29_);
lean_ctor_set(v___x_30_, 1, v___x_28_);
return v___x_30_;
}
}
static lean_object* _init_l_plat___closed__11(void){
_start:
{
lean_object* v___x_31_; lean_object* v___x_32_; lean_object* v___x_33_; 
v___x_31_ = lean_obj_once(&l_plat___closed__10, &l_plat___closed__10_once, _init_l_plat___closed__10);
v___x_32_ = lean_unsigned_to_nat(1616615u);
v___x_33_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_33_, 0, v___x_32_);
lean_ctor_set(v___x_33_, 1, v___x_31_);
return v___x_33_;
}
}
static lean_object* _init_l_plat___closed__12(void){
_start:
{
lean_object* v___x_34_; lean_object* v___x_35_; lean_object* v___x_36_; 
v___x_34_ = lean_obj_once(&l_plat___closed__11, &l_plat___closed__11_once, _init_l_plat___closed__11);
v___x_35_ = lp_erdos883_Erdos883_AsymBoxCert_KP3;
v___x_36_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_36_, 0, v___x_35_);
lean_ctor_set(v___x_36_, 1, v___x_34_);
return v___x_36_;
}
}
static lean_object* _init_l_plat___closed__13(void){
_start:
{
lean_object* v___x_37_; lean_object* v___x_38_; 
v___x_37_ = lean_unsigned_to_nat(34u);
v___x_38_ = lp_mathlib_Nat_cast___at___00Mathlib_Tactic_Linarith_SimplexAlgorithm_postprocess_spec__0(v___x_37_);
return v___x_38_;
}
}
static lean_object* _init_l_plat___closed__14(void){
_start:
{
lean_object* v___x_39_; lean_object* v___x_40_; lean_object* v___x_41_; 
v___x_39_ = lp_erdos883_Erdos883_AsymBoxCert_TT2;
v___x_40_ = lp_erdos883_Erdos883_AsymBoxCert_TU2;
v___x_41_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_41_, 0, v___x_40_);
lean_ctor_set(v___x_41_, 1, v___x_39_);
return v___x_41_;
}
}
static lean_object* _init_l_plat___closed__15(void){
_start:
{
lean_object* v___x_42_; lean_object* v___x_43_; lean_object* v___x_44_; 
v___x_42_ = lean_obj_once(&l_plat___closed__14, &l_plat___closed__14_once, _init_l_plat___closed__14);
v___x_43_ = lean_obj_once(&l_plat___closed__13, &l_plat___closed__13_once, _init_l_plat___closed__13);
v___x_44_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_44_, 0, v___x_43_);
lean_ctor_set(v___x_44_, 1, v___x_42_);
return v___x_44_;
}
}
static lean_object* _init_l_plat___closed__16(void){
_start:
{
lean_object* v___x_45_; lean_object* v___x_46_; lean_object* v___x_47_; 
v___x_45_ = lean_obj_once(&l_plat___closed__15, &l_plat___closed__15_once, _init_l_plat___closed__15);
v___x_46_ = lean_obj_once(&l_plat___closed__7, &l_plat___closed__7_once, _init_l_plat___closed__7);
v___x_47_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_47_, 0, v___x_46_);
lean_ctor_set(v___x_47_, 1, v___x_45_);
return v___x_47_;
}
}
static lean_object* _init_l_plat___closed__17(void){
_start:
{
lean_object* v___x_48_; lean_object* v___x_49_; lean_object* v___x_50_; 
v___x_48_ = lean_obj_once(&l_plat___closed__16, &l_plat___closed__16_once, _init_l_plat___closed__16);
v___x_49_ = lean_unsigned_to_nat(1113959u);
v___x_50_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_50_, 0, v___x_49_);
lean_ctor_set(v___x_50_, 1, v___x_48_);
return v___x_50_;
}
}
static lean_object* _init_l_plat___closed__18(void){
_start:
{
lean_object* v___x_51_; lean_object* v___x_52_; lean_object* v___x_53_; 
v___x_51_ = lean_obj_once(&l_plat___closed__17, &l_plat___closed__17_once, _init_l_plat___closed__17);
v___x_52_ = lp_erdos883_Erdos883_AsymBoxCert_KP2;
v___x_53_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_53_, 0, v___x_52_);
lean_ctor_set(v___x_53_, 1, v___x_51_);
return v___x_53_;
}
}
static lean_object* _init_l_plat___closed__19(void){
_start:
{
lean_object* v___x_54_; lean_object* v___x_55_; 
v___x_54_ = lean_unsigned_to_nat(512u);
v___x_55_ = lp_mathlib_Nat_cast___at___00Mathlib_Tactic_Linarith_SimplexAlgorithm_postprocess_spec__0(v___x_54_);
return v___x_55_;
}
}
static lean_object* _init_l_plat___closed__20(void){
_start:
{
lean_object* v___x_56_; lean_object* v___x_57_; lean_object* v___x_58_; 
v___x_56_ = lp_erdos883_Erdos883_AsymBoxCert_TT1;
v___x_57_ = lp_erdos883_Erdos883_AsymBoxCert_TU1;
v___x_58_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_58_, 0, v___x_57_);
lean_ctor_set(v___x_58_, 1, v___x_56_);
return v___x_58_;
}
}
static lean_object* _init_l_plat___closed__21(void){
_start:
{
lean_object* v___x_59_; lean_object* v___x_60_; lean_object* v___x_61_; 
v___x_59_ = lean_obj_once(&l_plat___closed__20, &l_plat___closed__20_once, _init_l_plat___closed__20);
v___x_60_ = lean_obj_once(&l_plat___closed__13, &l_plat___closed__13_once, _init_l_plat___closed__13);
v___x_61_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_61_, 0, v___x_60_);
lean_ctor_set(v___x_61_, 1, v___x_59_);
return v___x_61_;
}
}
static lean_object* _init_l_plat___closed__22(void){
_start:
{
lean_object* v___x_62_; lean_object* v___x_63_; lean_object* v___x_64_; 
v___x_62_ = lean_obj_once(&l_plat___closed__21, &l_plat___closed__21_once, _init_l_plat___closed__21);
v___x_63_ = lean_obj_once(&l_plat___closed__19, &l_plat___closed__19_once, _init_l_plat___closed__19);
v___x_64_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_64_, 0, v___x_63_);
lean_ctor_set(v___x_64_, 1, v___x_62_);
return v___x_64_;
}
}
static lean_object* _init_l_plat___closed__23(void){
_start:
{
lean_object* v___x_65_; lean_object* v___x_66_; lean_object* v___x_67_; 
v___x_65_ = lean_obj_once(&l_plat___closed__22, &l_plat___closed__22_once, _init_l_plat___closed__22);
v___x_66_ = lean_unsigned_to_nat(187891u);
v___x_67_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_67_, 0, v___x_66_);
lean_ctor_set(v___x_67_, 1, v___x_65_);
return v___x_67_;
}
}
static lean_object* _init_l_plat___closed__24(void){
_start:
{
lean_object* v___x_68_; lean_object* v___x_69_; lean_object* v___x_70_; 
v___x_68_ = lean_obj_once(&l_plat___closed__23, &l_plat___closed__23_once, _init_l_plat___closed__23);
v___x_69_ = lp_erdos883_Erdos883_AsymBoxCert_KP1;
v___x_70_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_70_, 0, v___x_69_);
lean_ctor_set(v___x_70_, 1, v___x_68_);
return v___x_70_;
}
}
static lean_object* _init_l_plat___closed__25(void){
_start:
{
lean_object* v___x_71_; lean_object* v___x_72_; 
v___x_71_ = lean_unsigned_to_nat(256u);
v___x_72_ = lp_mathlib_Nat_cast___at___00Mathlib_Tactic_Linarith_SimplexAlgorithm_postprocess_spec__0(v___x_71_);
return v___x_72_;
}
}
static lean_object* _init_l_plat___closed__26(void){
_start:
{
lean_object* v___x_73_; lean_object* v___x_74_; lean_object* v___x_75_; 
v___x_73_ = lp_erdos883_Erdos883_AsymBoxCert_TT0;
v___x_74_ = lp_erdos883_Erdos883_AsymBoxCert_TU0;
v___x_75_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_75_, 0, v___x_74_);
lean_ctor_set(v___x_75_, 1, v___x_73_);
return v___x_75_;
}
}
static lean_object* _init_l_plat___closed__27(void){
_start:
{
lean_object* v___x_76_; lean_object* v___x_77_; lean_object* v___x_78_; 
v___x_76_ = lean_obj_once(&l_plat___closed__26, &l_plat___closed__26_once, _init_l_plat___closed__26);
v___x_77_ = lean_obj_once(&l_plat___closed__13, &l_plat___closed__13_once, _init_l_plat___closed__13);
v___x_78_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_78_, 0, v___x_77_);
lean_ctor_set(v___x_78_, 1, v___x_76_);
return v___x_78_;
}
}
static lean_object* _init_l_plat___closed__28(void){
_start:
{
lean_object* v___x_79_; lean_object* v___x_80_; lean_object* v___x_81_; 
v___x_79_ = lean_obj_once(&l_plat___closed__27, &l_plat___closed__27_once, _init_l_plat___closed__27);
v___x_80_ = lean_obj_once(&l_plat___closed__25, &l_plat___closed__25_once, _init_l_plat___closed__25);
v___x_81_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_81_, 0, v___x_80_);
lean_ctor_set(v___x_81_, 1, v___x_79_);
return v___x_81_;
}
}
static lean_object* _init_l_plat___closed__29(void){
_start:
{
lean_object* v___x_82_; lean_object* v___x_83_; lean_object* v___x_84_; 
v___x_82_ = lean_obj_once(&l_plat___closed__28, &l_plat___closed__28_once, _init_l_plat___closed__28);
v___x_83_ = lean_unsigned_to_nat(81578u);
v___x_84_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_84_, 0, v___x_83_);
lean_ctor_set(v___x_84_, 1, v___x_82_);
return v___x_84_;
}
}
static lean_object* _init_l_plat___closed__30(void){
_start:
{
lean_object* v___x_85_; lean_object* v___x_86_; lean_object* v___x_87_; 
v___x_85_ = lean_obj_once(&l_plat___closed__29, &l_plat___closed__29_once, _init_l_plat___closed__29);
v___x_86_ = lp_erdos883_Erdos883_AsymBoxCert_KP0;
v___x_87_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_87_, 0, v___x_86_);
lean_ctor_set(v___x_87_, 1, v___x_85_);
return v___x_87_;
}
}
LEAN_EXPORT lean_object* l_plat(lean_object* v_pi_88_){
_start:
{
lean_object* v___x_89_; uint8_t v___x_90_; 
v___x_89_ = lean_unsigned_to_nat(0u);
v___x_90_ = lean_nat_dec_eq(v_pi_88_, v___x_89_);
if (v___x_90_ == 0)
{
lean_object* v___x_91_; uint8_t v___x_92_; 
v___x_91_ = lean_unsigned_to_nat(1u);
v___x_92_ = lean_nat_dec_eq(v_pi_88_, v___x_91_);
if (v___x_92_ == 0)
{
lean_object* v___x_93_; uint8_t v___x_94_; 
v___x_93_ = lean_unsigned_to_nat(2u);
v___x_94_ = lean_nat_dec_eq(v_pi_88_, v___x_93_);
if (v___x_94_ == 0)
{
lean_object* v___x_95_; uint8_t v___x_96_; 
v___x_95_ = lean_unsigned_to_nat(3u);
v___x_96_ = lean_nat_dec_eq(v_pi_88_, v___x_95_);
if (v___x_96_ == 0)
{
lean_object* v___x_97_; 
v___x_97_ = lean_obj_once(&l_plat___closed__6, &l_plat___closed__6_once, _init_l_plat___closed__6);
return v___x_97_;
}
else
{
lean_object* v___x_98_; 
v___x_98_ = lean_obj_once(&l_plat___closed__12, &l_plat___closed__12_once, _init_l_plat___closed__12);
return v___x_98_;
}
}
else
{
lean_object* v___x_99_; 
v___x_99_ = lean_obj_once(&l_plat___closed__18, &l_plat___closed__18_once, _init_l_plat___closed__18);
return v___x_99_;
}
}
else
{
lean_object* v___x_100_; 
v___x_100_ = lean_obj_once(&l_plat___closed__24, &l_plat___closed__24_once, _init_l_plat___closed__24);
return v___x_100_;
}
}
else
{
lean_object* v___x_101_; 
v___x_101_ = lean_obj_once(&l_plat___closed__30, &l_plat___closed__30_once, _init_l_plat___closed__30);
return v___x_101_;
}
}
}
LEAN_EXPORT lean_object* l_plat___boxed(lean_object* v_pi_102_){
_start:
{
lean_object* v_res_103_; 
v_res_103_ = l_plat(v_pi_102_);
lean_dec(v_pi_102_);
return v_res_103_;
}
}
LEAN_EXPORT lean_object* l_kindStr(uint8_t v_x_106_){
_start:
{
if (v_x_106_ == 0)
{
lean_object* v___x_107_; 
v___x_107_ = ((lean_object*)(l_kindStr___closed__0));
return v___x_107_;
}
else
{
lean_object* v___x_108_; 
v___x_108_ = ((lean_object*)(l_kindStr___closed__1));
return v___x_108_;
}
}
}
LEAN_EXPORT lean_object* l_kindStr___boxed(lean_object* v_x_109_){
_start:
{
uint8_t v_x_22__boxed_110_; lean_object* v_res_111_; 
v_x_22__boxed_110_ = lean_unbox(v_x_109_);
v_res_111_ = l_kindStr(v_x_22__boxed_110_);
return v_res_111_;
}
}
LEAN_EXPORT double l_ratFloat(lean_object* v_q_112_){
_start:
{
lean_object* v_num_113_; lean_object* v_den_114_; double v___x_115_; double v___x_116_; double v___x_117_; 
v_num_113_ = lean_ctor_get(v_q_112_, 0);
lean_inc(v_num_113_);
v_den_114_ = lean_ctor_get(v_q_112_, 1);
lean_inc(v_den_114_);
lean_dec_ref(v_q_112_);
v___x_115_ = l_Float_ofInt(v_num_113_);
lean_dec(v_num_113_);
v___x_116_ = lean_float_of_nat(v_den_114_);
v___x_117_ = lean_float_div(v___x_115_, v___x_116_);
return v___x_117_;
}
}
LEAN_EXPORT lean_object* l_ratFloat___boxed(lean_object* v_q_118_){
_start:
{
double v_res_119_; lean_object* v_r_120_; 
v_res_119_ = l_ratFloat(v_q_118_);
v_r_120_ = lean_box_float(v_res_119_);
return v_r_120_;
}
}
static lean_object* _init_l_fastGap___closed__0(void){
_start:
{
lean_object* v___x_121_; lean_object* v___x_122_; 
v___x_121_ = lean_unsigned_to_nat(6u);
v___x_122_ = lp_mathlib_Nat_cast___at___00Mathlib_Tactic_Linarith_SimplexAlgorithm_postprocess_spec__0(v___x_121_);
return v___x_122_;
}
}
LEAN_EXPORT lean_object* l_fastGap(lean_object* v_K_123_, lean_object* v_nref_124_, lean_object* v_e_125_, lean_object* v_thr_126_, lean_object* v_TU_127_, lean_object* v_TT_128_, lean_object* v_box_129_, lean_object* v_h_130_){
_start:
{
lean_object* v_fst_131_; lean_object* v_snd_132_; lean_object* v___x_133_; lean_object* v_snd_134_; lean_object* v_fst_135_; lean_object* v_fst_136_; lean_object* v_snd_137_; lean_object* v___x_138_; lean_object* v___x_139_; lean_object* v___x_140_; lean_object* v___x_141_; lean_object* v___x_142_; lean_object* v___x_143_; uint8_t v___x_144_; uint8_t v___x_145_; lean_object* v___x_146_; 
v_fst_131_ = lean_ctor_get(v_h_130_, 0);
lean_inc(v_fst_131_);
v_snd_132_ = lean_ctor_get(v_h_130_, 1);
lean_inc(v_snd_132_);
lean_dec_ref(v_h_130_);
lean_inc(v_nref_124_);
lean_inc_ref(v_K_123_);
v___x_133_ = lp_erdos883_Erdos883_AsymBoxCert_mdlF(v_K_123_, v_nref_124_, v_TU_127_, v_TT_128_);
v_snd_134_ = lean_ctor_get(v_snd_132_, 1);
lean_inc(v_snd_134_);
v_fst_135_ = lean_ctor_get(v_snd_132_, 0);
lean_inc(v_fst_135_);
lean_dec(v_snd_132_);
v_fst_136_ = lean_ctor_get(v_snd_134_, 0);
lean_inc(v_fst_136_);
v_snd_137_ = lean_ctor_get(v_snd_134_, 1);
lean_inc(v_snd_137_);
lean_dec(v_snd_134_);
v___x_138_ = lean_obj_once(&l_fastGap___closed__0, &l_fastGap___closed__0_once, _init_l_fastGap___closed__0);
v___x_139_ = lp_mathlib_Nat_cast___at___00Mathlib_Tactic_Linarith_SimplexAlgorithm_postprocess_spec__0(v_nref_124_);
lean_inc_ref(v___x_139_);
v___x_140_ = l_Rat_div(v___x_138_, v___x_139_);
lean_inc_ref_n(v___x_140_, 2);
v___x_141_ = l_Rat_mul(v_thr_126_, v___x_140_);
v___x_142_ = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(v___x_142_, 0, v___x_133_);
lean_ctor_set(v___x_142_, 1, v___x_140_);
lean_ctor_set(v___x_142_, 2, v_fst_131_);
lean_ctor_set(v___x_142_, 3, v___x_141_);
v___x_143_ = lp_erdos883_Erdos883_Asym_Box_boxpar(v_box_129_);
v___x_144_ = lean_unbox(v_fst_135_);
lean_dec(v_fst_135_);
v___x_145_ = lean_unbox(v_snd_137_);
lean_dec(v_snd_137_);
v___x_146_ = lp_erdos883_Erdos883_Mid_buildExplicit(v___x_142_, v___x_143_, v___x_144_, v_fst_136_, v___x_145_);
if (lean_obj_tag(v___x_146_) == 0)
{
lean_object* v___x_147_; 
lean_dec_ref(v___x_140_);
lean_dec_ref(v___x_139_);
lean_dec_ref(v_e_125_);
lean_dec_ref(v_K_123_);
v___x_147_ = lean_box(0);
return v___x_147_;
}
else
{
lean_object* v_val_148_; lean_object* v___x_150_; uint8_t v_isShared_151_; uint8_t v_isSharedCheck_160_; 
v_val_148_ = lean_ctor_get(v___x_146_, 0);
v_isSharedCheck_160_ = !lean_is_exclusive(v___x_146_);
if (v_isSharedCheck_160_ == 0)
{
v___x_150_ = v___x_146_;
v_isShared_151_ = v_isSharedCheck_160_;
goto v_resetjp_149_;
}
else
{
lean_inc(v_val_148_);
lean_dec(v___x_146_);
v___x_150_ = lean_box(0);
v_isShared_151_ = v_isSharedCheck_160_;
goto v_resetjp_149_;
}
v_resetjp_149_:
{
lean_object* v_tail_152_; lean_object* v___x_153_; lean_object* v___x_154_; lean_object* v___x_155_; lean_object* v___x_156_; lean_object* v___x_158_; 
v_tail_152_ = lean_ctor_get(v_K_123_, 4);
lean_inc_ref(v_tail_152_);
lean_dec_ref(v_K_123_);
v___x_153_ = lp_erdos883_Erdos883_Mid_fastSlack(v_val_148_, v___x_140_, v_e_125_);
v___x_154_ = l_Rat_sub(v___x_153_, v_tail_152_);
v___x_155_ = l_Rat_mul(v___x_154_, v___x_139_);
lean_dec_ref(v___x_154_);
v___x_156_ = l_Rat_div(v___x_155_, v___x_138_);
lean_dec_ref(v___x_155_);
if (v_isShared_151_ == 0)
{
lean_ctor_set(v___x_150_, 0, v___x_156_);
v___x_158_ = v___x_150_;
goto v_reusejp_157_;
}
else
{
lean_object* v_reuseFailAlloc_159_; 
v_reuseFailAlloc_159_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_159_, 0, v___x_156_);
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
LEAN_EXPORT lean_object* l_fastGap___boxed(lean_object* v_K_161_, lean_object* v_nref_162_, lean_object* v_e_163_, lean_object* v_thr_164_, lean_object* v_TU_165_, lean_object* v_TT_166_, lean_object* v_box_167_, lean_object* v_h_168_){
_start:
{
lean_object* v_res_169_; 
v_res_169_ = l_fastGap(v_K_161_, v_nref_162_, v_e_163_, v_thr_164_, v_TU_165_, v_TT_166_, v_box_167_, v_h_168_);
lean_dec_ref(v_thr_164_);
return v_res_169_;
}
}
LEAN_EXPORT lean_object* l_List_mapTR_loop___at___00main_spec__0(lean_object* v_M_170_, lean_object* v_a_171_, lean_object* v_a_172_){
_start:
{
if (lean_obj_tag(v_a_171_) == 0)
{
lean_object* v___x_173_; 
lean_dec(v_M_170_);
v___x_173_ = l_List_reverse___redArg(v_a_172_);
return v___x_173_;
}
else
{
lean_object* v_head_174_; lean_object* v_tail_175_; lean_object* v___x_177_; uint8_t v_isShared_178_; uint8_t v_isSharedCheck_184_; 
v_head_174_ = lean_ctor_get(v_a_171_, 0);
v_tail_175_ = lean_ctor_get(v_a_171_, 1);
v_isSharedCheck_184_ = !lean_is_exclusive(v_a_171_);
if (v_isSharedCheck_184_ == 0)
{
v___x_177_ = v_a_171_;
v_isShared_178_ = v_isSharedCheck_184_;
goto v_resetjp_176_;
}
else
{
lean_inc(v_tail_175_);
lean_inc(v_head_174_);
lean_dec(v_a_171_);
v___x_177_ = lean_box(0);
v_isShared_178_ = v_isSharedCheck_184_;
goto v_resetjp_176_;
}
v_resetjp_176_:
{
lean_object* v___x_179_; lean_object* v___x_181_; 
lean_inc(v_M_170_);
v___x_179_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_179_, 0, v_M_170_);
lean_ctor_set(v___x_179_, 1, v_head_174_);
if (v_isShared_178_ == 0)
{
lean_ctor_set(v___x_177_, 1, v_a_172_);
lean_ctor_set(v___x_177_, 0, v___x_179_);
v___x_181_ = v___x_177_;
goto v_reusejp_180_;
}
else
{
lean_object* v_reuseFailAlloc_183_; 
v_reuseFailAlloc_183_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v_reuseFailAlloc_183_, 0, v___x_179_);
lean_ctor_set(v_reuseFailAlloc_183_, 1, v_a_172_);
v___x_181_ = v_reuseFailAlloc_183_;
goto v_reusejp_180_;
}
v_reusejp_180_:
{
v_a_171_ = v_tail_175_;
v_a_172_ = v___x_181_;
goto _start;
}
}
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00main_spec__1(lean_object* v_a_185_, lean_object* v_a_186_){
_start:
{
if (lean_obj_tag(v_a_185_) == 0)
{
lean_object* v___x_187_; 
v___x_187_ = lean_array_to_list(v_a_186_);
return v___x_187_;
}
else
{
lean_object* v_head_188_; lean_object* v_tail_189_; lean_object* v___x_190_; lean_object* v___x_191_; lean_object* v___x_192_; lean_object* v___x_193_; 
v_head_188_ = lean_ctor_get(v_a_185_, 0);
lean_inc(v_head_188_);
v_tail_189_ = lean_ctor_get(v_a_185_, 1);
lean_inc(v_tail_189_);
lean_dec_ref_known(v_a_185_, 2);
v___x_190_ = lp_erdos883_Erdos883_Asym_Box_options;
v___x_191_ = lean_box(0);
v___x_192_ = l_List_mapTR_loop___at___00main_spec__0(v_head_188_, v___x_190_, v___x_191_);
v___x_193_ = l_List_foldl___at___00Array_appendList_spec__0___redArg(v_a_186_, v___x_192_);
v_a_185_ = v_tail_189_;
v_a_186_ = v___x_193_;
goto _start;
}
}
}
static lean_object* _init_l_List_forIn_x27_loop___at___00main_spec__2___redArg___closed__5(void){
_start:
{
lean_object* v___x_200_; lean_object* v___x_201_; 
v___x_200_ = lean_unsigned_to_nat(0u);
v___x_201_ = lp_mathlib_Nat_cast___at___00Mathlib_Tactic_Linarith_SimplexAlgorithm_postprocess_spec__0(v___x_200_);
return v___x_201_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00main_spec__2___redArg(lean_object* v_pi_202_, lean_object* v___x_203_, lean_object* v___x_204_, lean_object* v___x_205_, lean_object* v___x_206_, lean_object* v___x_207_, lean_object* v___x_208_, lean_object* v___x_209_, lean_object* v_fst_210_, lean_object* v_fst_211_, lean_object* v_fst_212_, lean_object* v_fst_213_, lean_object* v_fst_214_, lean_object* v_snd_215_, lean_object* v___x_216_, lean_object* v_as_x27_217_, uint8_t v_b_218_){
_start:
{
if (lean_obj_tag(v_as_x27_217_) == 0)
{
lean_object* v___x_220_; lean_object* v___x_221_; 
lean_dec_ref(v___x_216_);
lean_dec(v_snd_215_);
lean_dec(v_fst_214_);
lean_dec_ref(v_fst_212_);
lean_dec(v_fst_211_);
lean_dec_ref(v_fst_210_);
lean_dec(v___x_206_);
lean_dec(v___x_205_);
lean_dec(v___x_204_);
lean_dec(v___x_203_);
lean_dec(v_pi_202_);
v___x_220_ = lean_box(v_b_218_);
v___x_221_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_221_, 0, v___x_220_);
return v___x_221_;
}
else
{
if (v_b_218_ == 0)
{
lean_object* v_head_222_; lean_object* v_tail_223_; uint8_t v___x_224_; 
v_head_222_ = lean_ctor_get(v_as_x27_217_, 0);
v_tail_223_ = lean_ctor_get(v_as_x27_217_, 1);
lean_inc(v_head_222_);
lean_inc_ref(v___x_216_);
lean_inc(v_snd_215_);
lean_inc(v_fst_214_);
lean_inc_ref(v_fst_212_);
lean_inc(v_fst_211_);
lean_inc_ref(v_fst_210_);
v___x_224_ = lp_erdos883_Erdos883_AsymBoxCert_oneOK(v_fst_210_, v_fst_211_, v_fst_212_, v_fst_213_, v_fst_214_, v_snd_215_, v___x_216_, v_head_222_);
if (v___x_224_ == 0)
{
v_as_x27_217_ = v_tail_223_;
goto _start;
}
else
{
lean_object* v___x_226_; lean_object* v___x_227_; uint8_t v___x_228_; lean_object* v___y_230_; lean_object* v___y_231_; lean_object* v___y_232_; lean_object* v___x_255_; lean_object* v___y_257_; lean_object* v___x_291_; 
v___x_226_ = ((lean_object*)(l_List_forIn_x27_loop___at___00main_spec__2___redArg___closed__0));
v___x_227_ = ((lean_object*)(l_List_forIn_x27_loop___at___00main_spec__2___redArg___closed__1));
v___x_228_ = l_instDecidableEqRat_decEq(v___x_208_, v___x_209_);
v___x_255_ = lean_unsigned_to_nat(1u);
lean_inc(v_head_222_);
lean_inc_ref(v___x_216_);
lean_inc(v_snd_215_);
lean_inc(v_fst_214_);
lean_inc_ref(v_fst_212_);
lean_inc(v_fst_211_);
lean_inc_ref(v_fst_210_);
v___x_291_ = l_fastGap(v_fst_210_, v_fst_211_, v_fst_212_, v_fst_213_, v_fst_214_, v_snd_215_, v___x_216_, v_head_222_);
if (lean_obj_tag(v___x_291_) == 0)
{
lean_object* v___x_292_; 
v___x_292_ = lean_obj_once(&l_List_forIn_x27_loop___at___00main_spec__2___redArg___closed__5, &l_List_forIn_x27_loop___at___00main_spec__2___redArg___closed__5_once, _init_l_List_forIn_x27_loop___at___00main_spec__2___redArg___closed__5);
v___y_257_ = v___x_292_;
goto v___jp_256_;
}
else
{
lean_object* v_val_293_; 
v_val_293_ = lean_ctor_get(v___x_291_, 0);
lean_inc(v_val_293_);
lean_dec_ref_known(v___x_291_, 1);
v___y_257_ = v_val_293_;
goto v___jp_256_;
}
v___jp_229_:
{
lean_object* v___x_233_; lean_object* v___x_234_; lean_object* v___x_235_; lean_object* v___x_236_; double v___x_237_; lean_object* v___x_238_; lean_object* v___x_239_; lean_object* v___x_240_; lean_object* v___x_241_; lean_object* v___x_242_; lean_object* v___x_243_; lean_object* v___x_244_; lean_object* v___x_245_; 
v___x_233_ = l_Nat_reprFast(v___y_232_);
v___x_234_ = lean_string_append(v___y_230_, v___x_233_);
lean_dec_ref(v___x_233_);
v___x_235_ = ((lean_object*)(l_List_forIn_x27_loop___at___00main_spec__2___redArg___closed__2));
v___x_236_ = lean_string_append(v___x_234_, v___x_235_);
v___x_237_ = l_ratFloat(v___y_231_);
v___x_238_ = lean_float_to_string(v___x_237_);
v___x_239_ = lean_string_append(v___x_236_, v___x_238_);
lean_dec_ref(v___x_238_);
v___x_240_ = ((lean_object*)(l_List_forIn_x27_loop___at___00main_spec__2___redArg___closed__3));
v___x_241_ = lean_string_append(v___x_239_, v___x_240_);
v___x_242_ = lean_unsigned_to_nat(13u);
v___x_243_ = lean_array_get_borrowed(v___x_227_, v___x_207_, v___x_242_);
v___x_244_ = lean_string_append(v___x_241_, v___x_243_);
v___x_245_ = lp_batteries_IO_println___at___00Batteries_Tactic_Lint_lintCore_spec__3(v___x_244_);
if (lean_obj_tag(v___x_245_) == 0)
{
lean_dec_ref_known(v___x_245_, 1);
v_as_x27_217_ = v_tail_223_;
v_b_218_ = v___x_228_;
goto _start;
}
else
{
lean_object* v_a_247_; lean_object* v___x_249_; uint8_t v_isShared_250_; uint8_t v_isSharedCheck_254_; 
lean_dec_ref(v___x_216_);
lean_dec(v_snd_215_);
lean_dec(v_fst_214_);
lean_dec_ref(v_fst_212_);
lean_dec(v_fst_211_);
lean_dec_ref(v_fst_210_);
lean_dec(v___x_206_);
lean_dec(v___x_205_);
lean_dec(v___x_204_);
lean_dec(v___x_203_);
lean_dec(v_pi_202_);
v_a_247_ = lean_ctor_get(v___x_245_, 0);
v_isSharedCheck_254_ = !lean_is_exclusive(v___x_245_);
if (v_isSharedCheck_254_ == 0)
{
v___x_249_ = v___x_245_;
v_isShared_250_ = v_isSharedCheck_254_;
goto v_resetjp_248_;
}
else
{
lean_inc(v_a_247_);
lean_dec(v___x_245_);
v___x_249_ = lean_box(0);
v_isShared_250_ = v_isSharedCheck_254_;
goto v_resetjp_248_;
}
v_resetjp_248_:
{
lean_object* v___x_252_; 
if (v_isShared_250_ == 0)
{
v___x_252_ = v___x_249_;
goto v_reusejp_251_;
}
else
{
lean_object* v_reuseFailAlloc_253_; 
v_reuseFailAlloc_253_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_253_, 0, v_a_247_);
v___x_252_ = v_reuseFailAlloc_253_;
goto v_reusejp_251_;
}
v_reusejp_251_:
{
return v___x_252_;
}
}
}
}
v___jp_256_:
{
lean_object* v_snd_258_; lean_object* v_snd_259_; lean_object* v_fst_260_; lean_object* v_fst_261_; lean_object* v_fst_262_; lean_object* v_snd_263_; lean_object* v___x_264_; lean_object* v___x_265_; lean_object* v___x_266_; lean_object* v___x_267_; lean_object* v___x_268_; lean_object* v___x_269_; lean_object* v___x_270_; lean_object* v___x_271_; lean_object* v___x_272_; lean_object* v___x_273_; lean_object* v___x_274_; lean_object* v___x_275_; lean_object* v___x_276_; lean_object* v___x_277_; lean_object* v___x_278_; lean_object* v___x_279_; lean_object* v___x_280_; lean_object* v___x_281_; uint8_t v___x_282_; lean_object* v___x_283_; lean_object* v___x_284_; lean_object* v___x_285_; lean_object* v___x_286_; lean_object* v___x_287_; lean_object* v___x_288_; uint8_t v___x_289_; 
v_snd_258_ = lean_ctor_get(v_head_222_, 1);
v_snd_259_ = lean_ctor_get(v_snd_258_, 1);
v_fst_260_ = lean_ctor_get(v_head_222_, 0);
v_fst_261_ = lean_ctor_get(v_snd_258_, 0);
v_fst_262_ = lean_ctor_get(v_snd_259_, 0);
v_snd_263_ = lean_ctor_get(v_snd_259_, 1);
lean_inc(v_pi_202_);
v___x_264_ = l_Nat_reprFast(v_pi_202_);
v___x_265_ = lean_string_append(v___x_264_, v___x_226_);
lean_inc(v___x_203_);
v___x_266_ = l_Nat_reprFast(v___x_203_);
v___x_267_ = lean_string_append(v___x_265_, v___x_266_);
lean_dec_ref(v___x_266_);
v___x_268_ = lean_string_append(v___x_267_, v___x_226_);
lean_inc(v___x_204_);
v___x_269_ = l_Nat_reprFast(v___x_204_);
v___x_270_ = lean_string_append(v___x_268_, v___x_269_);
lean_dec_ref(v___x_269_);
v___x_271_ = lean_string_append(v___x_270_, v___x_226_);
lean_inc(v___x_205_);
v___x_272_ = l_Nat_reprFast(v___x_205_);
v___x_273_ = lean_string_append(v___x_271_, v___x_272_);
lean_dec_ref(v___x_272_);
v___x_274_ = lean_string_append(v___x_273_, v___x_226_);
lean_inc(v___x_206_);
v___x_275_ = l_Nat_reprFast(v___x_206_);
v___x_276_ = lean_string_append(v___x_274_, v___x_275_);
lean_dec_ref(v___x_275_);
v___x_277_ = ((lean_object*)(l_List_forIn_x27_loop___at___00main_spec__2___redArg___closed__4));
v___x_278_ = lean_string_append(v___x_276_, v___x_277_);
lean_inc(v_fst_260_);
v___x_279_ = l_Nat_reprFast(v_fst_260_);
v___x_280_ = lean_string_append(v___x_278_, v___x_279_);
lean_dec_ref(v___x_279_);
v___x_281_ = lean_string_append(v___x_280_, v___x_226_);
v___x_282_ = lean_unbox(v_fst_261_);
v___x_283_ = l_kindStr(v___x_282_);
v___x_284_ = lean_string_append(v___x_281_, v___x_283_);
lean_dec_ref(v___x_283_);
v___x_285_ = lean_string_append(v___x_284_, v___x_226_);
lean_inc(v_fst_262_);
v___x_286_ = l_Nat_reprFast(v_fst_262_);
v___x_287_ = lean_string_append(v___x_285_, v___x_286_);
lean_dec_ref(v___x_286_);
v___x_288_ = lean_string_append(v___x_287_, v___x_226_);
v___x_289_ = lean_unbox(v_snd_263_);
if (v___x_289_ == 0)
{
lean_object* v___x_290_; 
v___x_290_ = lean_unsigned_to_nat(0u);
v___y_230_ = v___x_288_;
v___y_231_ = v___y_257_;
v___y_232_ = v___x_290_;
goto v___jp_229_;
}
else
{
v___y_230_ = v___x_288_;
v___y_231_ = v___y_257_;
v___y_232_ = v___x_255_;
goto v___jp_229_;
}
}
}
}
else
{
lean_object* v_tail_294_; 
v_tail_294_ = lean_ctor_get(v_as_x27_217_, 1);
v_as_x27_217_ = v_tail_294_;
goto _start;
}
}
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00main_spec__2___redArg___boxed(lean_object** _args){
lean_object* v_pi_296_ = _args[0];
lean_object* v___x_297_ = _args[1];
lean_object* v___x_298_ = _args[2];
lean_object* v___x_299_ = _args[3];
lean_object* v___x_300_ = _args[4];
lean_object* v___x_301_ = _args[5];
lean_object* v___x_302_ = _args[6];
lean_object* v___x_303_ = _args[7];
lean_object* v_fst_304_ = _args[8];
lean_object* v_fst_305_ = _args[9];
lean_object* v_fst_306_ = _args[10];
lean_object* v_fst_307_ = _args[11];
lean_object* v_fst_308_ = _args[12];
lean_object* v_snd_309_ = _args[13];
lean_object* v___x_310_ = _args[14];
lean_object* v_as_x27_311_ = _args[15];
lean_object* v_b_312_ = _args[16];
lean_object* v___y_313_ = _args[17];
_start:
{
uint8_t v_b_boxed_314_; lean_object* v_res_315_; 
v_b_boxed_314_ = lean_unbox(v_b_312_);
v_res_315_ = l_List_forIn_x27_loop___at___00main_spec__2___redArg(v_pi_296_, v___x_297_, v___x_298_, v___x_299_, v___x_300_, v___x_301_, v___x_302_, v___x_303_, v_fst_304_, v_fst_305_, v_fst_306_, v_fst_307_, v_fst_308_, v_snd_309_, v___x_310_, v_as_x27_311_, v_b_boxed_314_);
lean_dec(v_as_x27_311_);
lean_dec_ref(v_fst_307_);
lean_dec_ref(v___x_303_);
lean_dec_ref(v___x_302_);
lean_dec_ref(v___x_301_);
return v_res_315_;
}
}
static lean_object* _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__3___closed__7(void){
_start:
{
lean_object* v___x_332_; lean_object* v___x_333_; lean_object* v___x_334_; 
v___x_332_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__3___closed__6));
v___x_333_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__3___closed__5));
v___x_334_ = l___private_Init_Data_List_Impl_0__List_flatMapTR_go___at___00main_spec__1(v___x_333_, v___x_332_);
return v___x_334_;
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__3(lean_object* v___x_340_, lean_object* v___x_341_, lean_object* v_pi_342_, lean_object* v___x_343_, lean_object* v___x_344_, lean_object* v_fst_345_, lean_object* v_fst_346_, lean_object* v_fst_347_, lean_object* v_fst_348_, lean_object* v_fst_349_, lean_object* v_snd_350_, lean_object* v_args_351_, lean_object* v_as_352_, size_t v_sz_353_, size_t v_i_354_, lean_object* v_b_355_){
_start:
{
lean_object* v_a_358_; uint8_t v___x_362_; 
v___x_362_ = lean_usize_dec_lt(v_i_354_, v_sz_353_);
if (v___x_362_ == 0)
{
lean_object* v___x_363_; 
lean_dec(v_snd_350_);
lean_dec(v_fst_349_);
lean_dec_ref(v_fst_347_);
lean_dec(v_fst_346_);
lean_dec_ref(v_fst_345_);
lean_dec(v_pi_342_);
v___x_363_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_363_, 0, v_b_355_);
return v___x_363_;
}
else
{
lean_object* v___x_364_; lean_object* v___x_369_; lean_object* v___x_370_; lean_object* v_a_371_; lean_object* v___x_372_; lean_object* v___x_373_; lean_object* v___x_374_; lean_object* v___x_375_; lean_object* v___x_376_; lean_object* v___x_377_; lean_object* v___x_378_; lean_object* v___x_379_; lean_object* v___x_380_; uint8_t v___x_381_; 
v___x_364_ = lean_box(0);
v___x_369_ = ((lean_object*)(l_List_forIn_x27_loop___at___00main_spec__2___redArg___closed__1));
v___x_370_ = lean_unsigned_to_nat(1u);
v_a_371_ = lean_array_uget_borrowed(v_as_352_, v_i_354_);
v___x_372_ = ((lean_object*)(l_List_forIn_x27_loop___at___00main_spec__2___redArg___closed__0));
v___x_373_ = lean_unsigned_to_nat(0u);
v___x_374_ = lean_box(0);
v___x_375_ = l_String_splitOnAux(v_a_371_, v___x_372_, v___x_373_, v___x_373_, v___x_373_, v___x_374_);
v___x_376_ = lean_array_mk(v___x_375_);
v___x_377_ = lean_array_get_borrowed(v___x_369_, v___x_376_, v___x_370_);
v___x_378_ = lean_string_utf8_byte_size(v___x_377_);
lean_inc(v___x_377_);
v___x_379_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_379_, 0, v___x_377_);
lean_ctor_set(v___x_379_, 1, v___x_373_);
lean_ctor_set(v___x_379_, 2, v___x_378_);
v___x_380_ = l_String_Slice_toNat_x21(v___x_379_);
lean_dec_ref_known(v___x_379_, 3);
v___x_381_ = lean_nat_dec_le(v___x_340_, v___x_380_);
if (v___x_381_ == 0)
{
lean_dec(v___x_380_);
lean_dec_ref(v___x_376_);
v_a_358_ = v___x_364_;
goto v___jp_357_;
}
else
{
uint8_t v___x_382_; 
v___x_382_ = lean_nat_dec_lt(v___x_380_, v___x_341_);
if (v___x_382_ == 0)
{
lean_dec(v___x_380_);
lean_dec_ref(v___x_376_);
v_a_358_ = v___x_364_;
goto v___jp_357_;
}
else
{
lean_object* v___x_383_; lean_object* v___x_384_; lean_object* v___x_385_; lean_object* v___x_386_; lean_object* v___x_387_; lean_object* v___x_388_; lean_object* v___x_389_; lean_object* v___x_390_; lean_object* v___x_391_; lean_object* v___x_392_; lean_object* v___x_393_; lean_object* v___x_394_; lean_object* v___x_395_; lean_object* v___x_396_; lean_object* v___x_397_; lean_object* v___x_398_; lean_object* v___y_400_; uint8_t v_found_401_; uint8_t v___x_429_; 
v___x_383_ = lean_unsigned_to_nat(2u);
v___x_384_ = lean_unsigned_to_nat(3u);
v___x_385_ = lean_unsigned_to_nat(4u);
v___x_386_ = lean_array_get_borrowed(v___x_369_, v___x_376_, v___x_383_);
v___x_387_ = lean_string_utf8_byte_size(v___x_386_);
lean_inc(v___x_386_);
v___x_388_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_388_, 0, v___x_386_);
lean_ctor_set(v___x_388_, 1, v___x_373_);
lean_ctor_set(v___x_388_, 2, v___x_387_);
v___x_389_ = l_String_Slice_toNat_x21(v___x_388_);
lean_dec_ref_known(v___x_388_, 3);
v___x_390_ = lean_array_get_borrowed(v___x_369_, v___x_376_, v___x_384_);
v___x_391_ = lean_string_utf8_byte_size(v___x_390_);
lean_inc(v___x_390_);
v___x_392_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_392_, 0, v___x_390_);
lean_ctor_set(v___x_392_, 1, v___x_373_);
lean_ctor_set(v___x_392_, 2, v___x_391_);
v___x_393_ = l_String_Slice_toNat_x21(v___x_392_);
lean_dec_ref_known(v___x_392_, 3);
v___x_394_ = lean_array_get_borrowed(v___x_369_, v___x_376_, v___x_385_);
v___x_395_ = lean_string_utf8_byte_size(v___x_394_);
lean_inc(v___x_394_);
v___x_396_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_396_, 0, v___x_394_);
lean_ctor_set(v___x_396_, 1, v___x_373_);
lean_ctor_set(v___x_396_, 2, v___x_395_);
v___x_397_ = l_String_Slice_toNat_x21(v___x_396_);
lean_dec_ref_known(v___x_396_, 3);
lean_inc(v___x_397_);
lean_inc(v___x_393_);
lean_inc(v___x_389_);
v___x_398_ = lp_erdos883_Erdos883_AsymBoxCert_gbox(v___x_389_, v___x_393_, v___x_397_);
lean_inc_ref(v___x_398_);
v___x_429_ = lp_erdos883_Erdos883_Asym_Box_isStrip(v___x_398_);
if (v___x_429_ == 0)
{
uint8_t v___x_430_; lean_object* v___y_432_; lean_object* v___y_433_; lean_object* v___y_434_; lean_object* v___y_445_; lean_object* v___y_446_; lean_object* v___y_447_; lean_object* v___y_448_; lean_object* v___x_455_; lean_object* v___x_456_; lean_object* v___x_457_; lean_object* v___x_458_; lean_object* v___x_459_; uint8_t v___y_461_; lean_object* v___x_499_; lean_object* v___x_500_; lean_object* v___x_501_; uint8_t v___x_502_; 
v___x_430_ = l_instDecidableEqRat_decEq(v___x_343_, v___x_344_);
v___x_455_ = lean_unsigned_to_nat(8u);
v___x_456_ = lean_array_get_borrowed(v___x_369_, v___x_376_, v___x_455_);
v___x_457_ = lean_string_utf8_byte_size(v___x_456_);
lean_inc(v___x_456_);
v___x_458_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_458_, 0, v___x_456_);
lean_ctor_set(v___x_458_, 1, v___x_373_);
lean_ctor_set(v___x_458_, 2, v___x_457_);
v___x_459_ = l_String_Slice_toNat_x21(v___x_458_);
lean_dec_ref_known(v___x_458_, 3);
v___x_499_ = lean_unsigned_to_nat(10u);
v___x_500_ = lean_array_get_borrowed(v___x_369_, v___x_376_, v___x_499_);
v___x_501_ = ((lean_object*)(l_kindStr___closed__0));
v___x_502_ = lean_string_dec_eq(v___x_500_, v___x_501_);
if (v___x_502_ == 0)
{
uint8_t v___x_503_; 
v___x_503_ = 1;
v___y_461_ = v___x_503_;
goto v___jp_460_;
}
else
{
uint8_t v___x_504_; 
v___x_504_ = 0;
v___y_461_ = v___x_504_;
goto v___jp_460_;
}
v___jp_431_:
{
double v___x_435_; lean_object* v___x_436_; lean_object* v___x_437_; lean_object* v___x_438_; lean_object* v___x_439_; lean_object* v___x_440_; lean_object* v___x_441_; lean_object* v___x_442_; lean_object* v___x_443_; 
v___x_435_ = l_ratFloat(v___y_434_);
v___x_436_ = lean_float_to_string(v___x_435_);
v___x_437_ = lean_string_append(v___y_432_, v___x_436_);
lean_dec_ref(v___x_436_);
v___x_438_ = ((lean_object*)(l_List_forIn_x27_loop___at___00main_spec__2___redArg___closed__3));
v___x_439_ = lean_string_append(v___x_437_, v___x_438_);
v___x_440_ = lean_unsigned_to_nat(13u);
v___x_441_ = lean_array_get_borrowed(v___x_369_, v___x_376_, v___x_440_);
v___x_442_ = lean_string_append(v___x_439_, v___x_441_);
v___x_443_ = lp_batteries_IO_println___at___00Batteries_Tactic_Lint_lintCore_spec__3(v___x_442_);
if (lean_obj_tag(v___x_443_) == 0)
{
lean_dec_ref_known(v___x_443_, 1);
v___y_400_ = v___y_433_;
v_found_401_ = v___x_430_;
goto v___jp_399_;
}
else
{
lean_dec(v___y_433_);
lean_dec_ref(v___x_398_);
lean_dec(v___x_397_);
lean_dec(v___x_393_);
lean_dec(v___x_389_);
lean_dec(v___x_380_);
lean_dec_ref(v___x_376_);
lean_dec(v_snd_350_);
lean_dec(v_fst_349_);
lean_dec_ref(v_fst_347_);
lean_dec(v_fst_346_);
lean_dec_ref(v_fst_345_);
lean_dec(v_pi_342_);
return v___x_443_;
}
}
v___jp_444_:
{
lean_object* v___x_449_; lean_object* v___x_450_; lean_object* v___x_451_; lean_object* v___x_452_; 
v___x_449_ = lean_string_append(v___y_445_, v___y_448_);
v___x_450_ = ((lean_object*)(l_List_forIn_x27_loop___at___00main_spec__2___redArg___closed__2));
v___x_451_ = lean_string_append(v___x_449_, v___x_450_);
lean_inc_ref(v___x_398_);
lean_inc(v_snd_350_);
lean_inc(v_fst_349_);
lean_inc_ref(v_fst_347_);
lean_inc(v_fst_346_);
lean_inc_ref(v_fst_345_);
v___x_452_ = l_fastGap(v_fst_345_, v_fst_346_, v_fst_347_, v_fst_348_, v_fst_349_, v_snd_350_, v___x_398_, v___y_446_);
if (lean_obj_tag(v___x_452_) == 0)
{
lean_object* v___x_453_; 
v___x_453_ = lean_obj_once(&l_List_forIn_x27_loop___at___00main_spec__2___redArg___closed__5, &l_List_forIn_x27_loop___at___00main_spec__2___redArg___closed__5_once, _init_l_List_forIn_x27_loop___at___00main_spec__2___redArg___closed__5);
v___y_432_ = v___x_451_;
v___y_433_ = v___y_447_;
v___y_434_ = v___x_453_;
goto v___jp_431_;
}
else
{
lean_object* v_val_454_; 
v_val_454_ = lean_ctor_get(v___x_452_, 0);
lean_inc(v_val_454_);
lean_dec_ref_known(v___x_452_, 1);
v___y_432_ = v___x_451_;
v___y_433_ = v___y_447_;
v___y_434_ = v_val_454_;
goto v___jp_431_;
}
}
v___jp_460_:
{
lean_object* v___x_462_; lean_object* v___x_463_; lean_object* v___x_464_; lean_object* v___x_465_; lean_object* v___x_466_; lean_object* v___x_467_; lean_object* v___x_468_; lean_object* v___x_469_; uint8_t v___x_470_; lean_object* v___x_471_; lean_object* v___x_472_; lean_object* v___x_473_; lean_object* v___x_474_; lean_object* v___x_475_; lean_object* v___x_476_; lean_object* v___x_477_; lean_object* v___x_478_; lean_object* v___x_479_; uint8_t v___x_480_; 
v___x_462_ = lean_unsigned_to_nat(11u);
v___x_463_ = lean_array_get_borrowed(v___x_369_, v___x_376_, v___x_462_);
v___x_464_ = lean_string_utf8_byte_size(v___x_463_);
lean_inc(v___x_463_);
v___x_465_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_465_, 0, v___x_463_);
lean_ctor_set(v___x_465_, 1, v___x_373_);
lean_ctor_set(v___x_465_, 2, v___x_464_);
v___x_466_ = l_String_Slice_toNat_x21(v___x_465_);
lean_dec_ref_known(v___x_465_, 3);
v___x_467_ = lean_unsigned_to_nat(12u);
v___x_468_ = lean_array_get_borrowed(v___x_369_, v___x_376_, v___x_467_);
v___x_469_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__3___closed__1));
v___x_470_ = lean_string_dec_eq(v___x_468_, v___x_469_);
v___x_471_ = lean_box(v___x_470_);
v___x_472_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_472_, 0, v___x_466_);
lean_ctor_set(v___x_472_, 1, v___x_471_);
v___x_473_ = lean_box(v___y_461_);
v___x_474_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_474_, 0, v___x_473_);
lean_ctor_set(v___x_474_, 1, v___x_472_);
v___x_475_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_475_, 0, v___x_459_);
lean_ctor_set(v___x_475_, 1, v___x_474_);
v___x_476_ = lean_obj_once(&l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__3___closed__7, &l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__3___closed__7_once, _init_l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__3___closed__7);
lean_inc_ref(v___x_475_);
v___x_477_ = lean_alloc_ctor(1, 2, 0);
lean_ctor_set(v___x_477_, 0, v___x_475_);
lean_ctor_set(v___x_477_, 1, v___x_476_);
v___x_478_ = l_List_get_x21Internal___redArg(v___x_369_, v_args_351_, v___x_373_);
v___x_479_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__3___closed__8));
v___x_480_ = lean_string_dec_eq(v___x_478_, v___x_479_);
lean_dec(v___x_478_);
if (v___x_480_ == 0)
{
lean_dec_ref_known(v___x_475_, 2);
v___y_400_ = v___x_477_;
v_found_401_ = v___x_429_;
goto v___jp_399_;
}
else
{
lean_object* v___x_481_; lean_object* v___x_482_; lean_object* v___x_483_; lean_object* v___x_484_; lean_object* v___x_485_; lean_object* v___x_486_; lean_object* v___x_487_; lean_object* v___x_488_; lean_object* v___x_489_; lean_object* v___x_490_; lean_object* v___x_491_; lean_object* v___x_492_; lean_object* v___x_493_; lean_object* v___x_494_; lean_object* v___x_495_; uint8_t v___x_496_; 
lean_inc(v_pi_342_);
v___x_481_ = l_Nat_reprFast(v_pi_342_);
v___x_482_ = lean_string_append(v___x_481_, v___x_372_);
lean_inc(v___x_380_);
v___x_483_ = l_Nat_reprFast(v___x_380_);
v___x_484_ = lean_string_append(v___x_482_, v___x_483_);
lean_dec_ref(v___x_483_);
v___x_485_ = lean_string_append(v___x_484_, v___x_372_);
lean_inc(v___x_389_);
v___x_486_ = l_Nat_reprFast(v___x_389_);
v___x_487_ = lean_string_append(v___x_485_, v___x_486_);
lean_dec_ref(v___x_486_);
v___x_488_ = lean_string_append(v___x_487_, v___x_372_);
lean_inc(v___x_393_);
v___x_489_ = l_Nat_reprFast(v___x_393_);
v___x_490_ = lean_string_append(v___x_488_, v___x_489_);
lean_dec_ref(v___x_489_);
v___x_491_ = lean_string_append(v___x_490_, v___x_372_);
lean_inc(v___x_397_);
v___x_492_ = l_Nat_reprFast(v___x_397_);
v___x_493_ = lean_string_append(v___x_491_, v___x_492_);
lean_dec_ref(v___x_492_);
v___x_494_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__3___closed__9));
v___x_495_ = lean_string_append(v___x_493_, v___x_494_);
lean_inc_ref(v___x_475_);
lean_inc_ref(v___x_398_);
lean_inc(v_snd_350_);
lean_inc(v_fst_349_);
lean_inc_ref(v_fst_347_);
lean_inc(v_fst_346_);
lean_inc_ref(v_fst_345_);
v___x_496_ = lp_erdos883_Erdos883_AsymBoxCert_oneOK(v_fst_345_, v_fst_346_, v_fst_347_, v_fst_348_, v_fst_349_, v_snd_350_, v___x_398_, v___x_475_);
if (v___x_496_ == 0)
{
lean_object* v___x_497_; 
v___x_497_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__3___closed__10));
v___y_445_ = v___x_495_;
v___y_446_ = v___x_475_;
v___y_447_ = v___x_477_;
v___y_448_ = v___x_497_;
goto v___jp_444_;
}
else
{
lean_object* v___x_498_; 
v___x_498_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__3___closed__11));
v___y_445_ = v___x_495_;
v___y_446_ = v___x_475_;
v___y_447_ = v___x_477_;
v___y_448_ = v___x_498_;
goto v___jp_444_;
}
}
}
}
else
{
lean_object* v___x_505_; lean_object* v___x_506_; lean_object* v___x_507_; lean_object* v___x_508_; lean_object* v___x_509_; lean_object* v___x_510_; lean_object* v___x_511_; lean_object* v___x_512_; lean_object* v___x_513_; lean_object* v___x_514_; lean_object* v___x_515_; lean_object* v___x_516_; lean_object* v___x_517_; lean_object* v___x_518_; lean_object* v___x_519_; lean_object* v___x_520_; 
lean_dec_ref(v___x_398_);
lean_dec_ref(v___x_376_);
lean_inc(v_pi_342_);
v___x_505_ = l_Nat_reprFast(v_pi_342_);
v___x_506_ = lean_string_append(v___x_505_, v___x_372_);
v___x_507_ = l_Nat_reprFast(v___x_380_);
v___x_508_ = lean_string_append(v___x_506_, v___x_507_);
lean_dec_ref(v___x_507_);
v___x_509_ = lean_string_append(v___x_508_, v___x_372_);
v___x_510_ = l_Nat_reprFast(v___x_389_);
v___x_511_ = lean_string_append(v___x_509_, v___x_510_);
lean_dec_ref(v___x_510_);
v___x_512_ = lean_string_append(v___x_511_, v___x_372_);
v___x_513_ = l_Nat_reprFast(v___x_393_);
v___x_514_ = lean_string_append(v___x_512_, v___x_513_);
lean_dec_ref(v___x_513_);
v___x_515_ = lean_string_append(v___x_514_, v___x_372_);
v___x_516_ = l_Nat_reprFast(v___x_397_);
v___x_517_ = lean_string_append(v___x_515_, v___x_516_);
lean_dec_ref(v___x_516_);
v___x_518_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__3___closed__12));
v___x_519_ = lean_string_append(v___x_517_, v___x_518_);
v___x_520_ = lp_batteries_IO_println___at___00Batteries_Tactic_Lint_lintCore_spec__3(v___x_519_);
if (lean_obj_tag(v___x_520_) == 0)
{
lean_dec_ref_known(v___x_520_, 1);
goto v___jp_365_;
}
else
{
lean_dec(v_snd_350_);
lean_dec(v_fst_349_);
lean_dec_ref(v_fst_347_);
lean_dec(v_fst_346_);
lean_dec_ref(v_fst_345_);
lean_dec(v_pi_342_);
return v___x_520_;
}
}
v___jp_399_:
{
lean_object* v___x_402_; 
lean_inc(v_snd_350_);
lean_inc(v_fst_349_);
lean_inc_ref(v_fst_347_);
lean_inc(v_fst_346_);
lean_inc_ref(v_fst_345_);
lean_inc(v___x_397_);
lean_inc(v___x_393_);
lean_inc(v___x_389_);
lean_inc(v___x_380_);
lean_inc(v_pi_342_);
v___x_402_ = l_List_forIn_x27_loop___at___00main_spec__2___redArg(v_pi_342_, v___x_380_, v___x_389_, v___x_393_, v___x_397_, v___x_376_, v___x_343_, v___x_344_, v_fst_345_, v_fst_346_, v_fst_347_, v_fst_348_, v_fst_349_, v_snd_350_, v___x_398_, v___y_400_, v_found_401_);
lean_dec(v___y_400_);
lean_dec_ref(v___x_376_);
if (lean_obj_tag(v___x_402_) == 0)
{
lean_object* v_a_403_; uint8_t v___x_404_; 
v_a_403_ = lean_ctor_get(v___x_402_, 0);
lean_inc(v_a_403_);
lean_dec_ref_known(v___x_402_, 1);
v___x_404_ = lean_unbox(v_a_403_);
lean_dec(v_a_403_);
if (v___x_404_ == 0)
{
lean_object* v___x_405_; lean_object* v___x_406_; lean_object* v___x_407_; lean_object* v___x_408_; lean_object* v___x_409_; lean_object* v___x_410_; lean_object* v___x_411_; lean_object* v___x_412_; lean_object* v___x_413_; lean_object* v___x_414_; lean_object* v___x_415_; lean_object* v___x_416_; lean_object* v___x_417_; lean_object* v___x_418_; lean_object* v___x_419_; lean_object* v___x_420_; 
lean_inc(v_pi_342_);
v___x_405_ = l_Nat_reprFast(v_pi_342_);
v___x_406_ = lean_string_append(v___x_405_, v___x_372_);
v___x_407_ = l_Nat_reprFast(v___x_380_);
v___x_408_ = lean_string_append(v___x_406_, v___x_407_);
lean_dec_ref(v___x_407_);
v___x_409_ = lean_string_append(v___x_408_, v___x_372_);
v___x_410_ = l_Nat_reprFast(v___x_389_);
v___x_411_ = lean_string_append(v___x_409_, v___x_410_);
lean_dec_ref(v___x_410_);
v___x_412_ = lean_string_append(v___x_411_, v___x_372_);
v___x_413_ = l_Nat_reprFast(v___x_393_);
v___x_414_ = lean_string_append(v___x_412_, v___x_413_);
lean_dec_ref(v___x_413_);
v___x_415_ = lean_string_append(v___x_414_, v___x_372_);
v___x_416_ = l_Nat_reprFast(v___x_397_);
v___x_417_ = lean_string_append(v___x_415_, v___x_416_);
lean_dec_ref(v___x_416_);
v___x_418_ = ((lean_object*)(l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__3___closed__0));
v___x_419_ = lean_string_append(v___x_417_, v___x_418_);
v___x_420_ = lp_batteries_IO_println___at___00Batteries_Tactic_Lint_lintCore_spec__3(v___x_419_);
if (lean_obj_tag(v___x_420_) == 0)
{
lean_dec_ref_known(v___x_420_, 1);
goto v___jp_365_;
}
else
{
lean_dec(v_snd_350_);
lean_dec(v_fst_349_);
lean_dec_ref(v_fst_347_);
lean_dec(v_fst_346_);
lean_dec_ref(v_fst_345_);
lean_dec(v_pi_342_);
return v___x_420_;
}
}
else
{
lean_dec(v___x_397_);
lean_dec(v___x_393_);
lean_dec(v___x_389_);
lean_dec(v___x_380_);
goto v___jp_365_;
}
}
else
{
lean_object* v_a_421_; lean_object* v___x_423_; uint8_t v_isShared_424_; uint8_t v_isSharedCheck_428_; 
lean_dec(v___x_397_);
lean_dec(v___x_393_);
lean_dec(v___x_389_);
lean_dec(v___x_380_);
lean_dec(v_snd_350_);
lean_dec(v_fst_349_);
lean_dec_ref(v_fst_347_);
lean_dec(v_fst_346_);
lean_dec_ref(v_fst_345_);
lean_dec(v_pi_342_);
v_a_421_ = lean_ctor_get(v___x_402_, 0);
v_isSharedCheck_428_ = !lean_is_exclusive(v___x_402_);
if (v_isSharedCheck_428_ == 0)
{
v___x_423_ = v___x_402_;
v_isShared_424_ = v_isSharedCheck_428_;
goto v_resetjp_422_;
}
else
{
lean_inc(v_a_421_);
lean_dec(v___x_402_);
v___x_423_ = lean_box(0);
v_isShared_424_ = v_isSharedCheck_428_;
goto v_resetjp_422_;
}
v_resetjp_422_:
{
lean_object* v___x_426_; 
if (v_isShared_424_ == 0)
{
v___x_426_ = v___x_423_;
goto v_reusejp_425_;
}
else
{
lean_object* v_reuseFailAlloc_427_; 
v_reuseFailAlloc_427_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_427_, 0, v_a_421_);
v___x_426_ = v_reuseFailAlloc_427_;
goto v_reusejp_425_;
}
v_reusejp_425_:
{
return v___x_426_;
}
}
}
}
}
}
v___jp_365_:
{
lean_object* v___x_366_; lean_object* v_flush_367_; lean_object* v___x_368_; 
v___x_366_ = lean_get_stdout();
v_flush_367_ = lean_ctor_get(v___x_366_, 0);
lean_inc_ref(v_flush_367_);
lean_dec_ref(v___x_366_);
v___x_368_ = lean_apply_1(v_flush_367_, lean_box(0));
if (lean_obj_tag(v___x_368_) == 0)
{
lean_dec_ref_known(v___x_368_, 1);
v_a_358_ = v___x_364_;
goto v___jp_357_;
}
else
{
lean_dec(v_snd_350_);
lean_dec(v_fst_349_);
lean_dec_ref(v_fst_347_);
lean_dec(v_fst_346_);
lean_dec_ref(v_fst_345_);
lean_dec(v_pi_342_);
return v___x_368_;
}
}
}
v___jp_357_:
{
size_t v___x_359_; size_t v___x_360_; 
v___x_359_ = ((size_t)1ULL);
v___x_360_ = lean_usize_add(v_i_354_, v___x_359_);
v_i_354_ = v___x_360_;
v_b_355_ = v_a_358_;
goto _start;
}
}
}
LEAN_EXPORT lean_object* l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__3___boxed(lean_object** _args){
lean_object* v___x_521_ = _args[0];
lean_object* v___x_522_ = _args[1];
lean_object* v_pi_523_ = _args[2];
lean_object* v___x_524_ = _args[3];
lean_object* v___x_525_ = _args[4];
lean_object* v_fst_526_ = _args[5];
lean_object* v_fst_527_ = _args[6];
lean_object* v_fst_528_ = _args[7];
lean_object* v_fst_529_ = _args[8];
lean_object* v_fst_530_ = _args[9];
lean_object* v_snd_531_ = _args[10];
lean_object* v_args_532_ = _args[11];
lean_object* v_as_533_ = _args[12];
lean_object* v_sz_534_ = _args[13];
lean_object* v_i_535_ = _args[14];
lean_object* v_b_536_ = _args[15];
lean_object* v___y_537_ = _args[16];
_start:
{
size_t v_sz_boxed_538_; size_t v_i_boxed_539_; lean_object* v_res_540_; 
v_sz_boxed_538_ = lean_unbox_usize(v_sz_534_);
lean_dec(v_sz_534_);
v_i_boxed_539_ = lean_unbox_usize(v_i_535_);
lean_dec(v_i_535_);
v_res_540_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__3(v___x_521_, v___x_522_, v_pi_523_, v___x_524_, v___x_525_, v_fst_526_, v_fst_527_, v_fst_528_, v_fst_529_, v_fst_530_, v_snd_531_, v_args_532_, v_as_533_, v_sz_boxed_538_, v_i_boxed_539_, v_b_536_);
lean_dec_ref(v_as_533_);
lean_dec(v_args_532_);
lean_dec_ref(v_fst_529_);
lean_dec_ref(v___x_525_);
lean_dec_ref(v___x_524_);
lean_dec(v___x_522_);
lean_dec(v___x_521_);
return v_res_540_;
}
}
static lean_object* _init_l_main___closed__1(void){
_start:
{
lean_object* v___x_542_; lean_object* v___x_543_; 
v___x_542_ = lean_obj_once(&l_List_forIn_x27_loop___at___00main_spec__2___redArg___closed__5, &l_List_forIn_x27_loop___at___00main_spec__2___redArg___closed__5_once, _init_l_List_forIn_x27_loop___at___00main_spec__2___redArg___closed__5);
v___x_543_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_543_, 0, v___x_542_);
lean_ctor_set(v___x_543_, 1, v___x_542_);
return v___x_543_;
}
}
static lean_object* _init_l_main___closed__2(void){
_start:
{
lean_object* v___x_544_; lean_object* v___x_545_; lean_object* v___x_546_; 
v___x_544_ = lean_obj_once(&l_main___closed__1, &l_main___closed__1_once, _init_l_main___closed__1);
v___x_545_ = lean_unsigned_to_nat(0u);
v___x_546_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_546_, 0, v___x_545_);
lean_ctor_set(v___x_546_, 1, v___x_544_);
return v___x_546_;
}
}
static lean_object* _init_l_main___closed__3(void){
_start:
{
lean_object* v___x_547_; lean_object* v___x_548_; lean_object* v___x_549_; 
v___x_547_ = lean_obj_once(&l_main___closed__2, &l_main___closed__2_once, _init_l_main___closed__2);
v___x_548_ = lp_erdos883_Erdos883_Asym_K1;
v___x_549_ = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(v___x_549_, 0, v___x_548_);
lean_ctor_set(v___x_549_, 1, v___x_547_);
return v___x_549_;
}
}
LEAN_EXPORT lean_object* _lean_main(lean_object* v_args_550_){
_start:
{
lean_object* v___x_564_; lean_object* v___x_565_; lean_object* v___x_566_; lean_object* v___x_567_; lean_object* v___x_568_; lean_object* v___x_569_; lean_object* v_pi_570_; lean_object* v___x_571_; lean_object* v_snd_572_; lean_object* v_snd_573_; lean_object* v_snd_574_; lean_object* v_snd_575_; lean_object* v_fst_576_; lean_object* v_fst_577_; lean_object* v_fst_578_; lean_object* v_fst_579_; lean_object* v_fst_580_; lean_object* v_snd_581_; lean_object* v___x_582_; lean_object* v___x_583_; lean_object* v___x_584_; lean_object* v_snd_585_; lean_object* v_snd_586_; lean_object* v_fst_587_; lean_object* v_fst_588_; lean_object* v_fst_589_; lean_object* v_snd_590_; uint8_t v___x_591_; 
v___x_564_ = ((lean_object*)(l_List_forIn_x27_loop___at___00main_spec__2___redArg___closed__1));
v___x_565_ = lean_unsigned_to_nat(1u);
v___x_566_ = l_List_get_x21Internal___redArg(v___x_564_, v_args_550_, v___x_565_);
v___x_567_ = lean_unsigned_to_nat(0u);
v___x_568_ = lean_string_utf8_byte_size(v___x_566_);
v___x_569_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_569_, 0, v___x_566_);
lean_ctor_set(v___x_569_, 1, v___x_567_);
lean_ctor_set(v___x_569_, 2, v___x_568_);
v_pi_570_ = l_String_Slice_toNat_x21(v___x_569_);
lean_dec_ref_known(v___x_569_, 3);
v___x_571_ = l_plat(v_pi_570_);
v_snd_572_ = lean_ctor_get(v___x_571_, 1);
lean_inc(v_snd_572_);
v_snd_573_ = lean_ctor_get(v_snd_572_, 1);
lean_inc(v_snd_573_);
v_snd_574_ = lean_ctor_get(v_snd_573_, 1);
lean_inc(v_snd_574_);
v_snd_575_ = lean_ctor_get(v_snd_574_, 1);
lean_inc(v_snd_575_);
v_fst_576_ = lean_ctor_get(v___x_571_, 0);
lean_inc(v_fst_576_);
lean_dec_ref(v___x_571_);
v_fst_577_ = lean_ctor_get(v_snd_572_, 0);
lean_inc(v_fst_577_);
lean_dec(v_snd_572_);
v_fst_578_ = lean_ctor_get(v_snd_573_, 0);
lean_inc(v_fst_578_);
lean_dec(v_snd_573_);
v_fst_579_ = lean_ctor_get(v_snd_574_, 0);
lean_inc(v_fst_579_);
lean_dec(v_snd_574_);
v_fst_580_ = lean_ctor_get(v_snd_575_, 0);
lean_inc(v_fst_580_);
v_snd_581_ = lean_ctor_get(v_snd_575_, 1);
lean_inc(v_snd_581_);
lean_dec(v_snd_575_);
v___x_582_ = lp_erdos883_Erdos883_Asym_plateaus;
v___x_583_ = lean_obj_once(&l_main___closed__3, &l_main___closed__3_once, _init_l_main___closed__3);
lean_inc(v_pi_570_);
v___x_584_ = l_List_getD___redArg(v___x_582_, v_pi_570_, v___x_583_);
v_snd_585_ = lean_ctor_get(v___x_584_, 1);
lean_inc(v_snd_585_);
v_snd_586_ = lean_ctor_get(v_snd_585_, 1);
lean_inc(v_snd_586_);
v_fst_587_ = lean_ctor_get(v___x_584_, 0);
lean_inc(v_fst_587_);
lean_dec(v___x_584_);
v_fst_588_ = lean_ctor_get(v_snd_585_, 0);
lean_inc(v_fst_588_);
lean_dec(v_snd_585_);
v_fst_589_ = lean_ctor_get(v_snd_586_, 0);
lean_inc(v_fst_589_);
v_snd_590_ = lean_ctor_get(v_snd_586_, 1);
lean_inc(v_snd_590_);
lean_dec(v_snd_586_);
v___x_591_ = lean_nat_dec_eq(v_fst_577_, v_fst_588_);
lean_dec(v_fst_588_);
if (v___x_591_ == 0)
{
lean_dec(v_snd_590_);
lean_dec(v_fst_589_);
lean_dec(v_fst_587_);
lean_dec(v_snd_581_);
lean_dec(v_fst_580_);
lean_dec(v_fst_579_);
lean_dec(v_fst_578_);
lean_dec(v_fst_577_);
lean_dec(v_fst_576_);
lean_dec(v_pi_570_);
lean_dec(v_args_550_);
goto v___jp_552_;
}
else
{
uint8_t v___x_592_; 
v___x_592_ = l_instDecidableEqRat_decEq(v_fst_578_, v_fst_589_);
lean_dec(v_fst_589_);
if (v___x_592_ == 0)
{
lean_dec(v_snd_590_);
lean_dec(v_fst_587_);
lean_dec(v_snd_581_);
lean_dec(v_fst_580_);
lean_dec(v_fst_579_);
lean_dec(v_fst_578_);
lean_dec(v_fst_577_);
lean_dec(v_fst_576_);
lean_dec(v_pi_570_);
lean_dec(v_args_550_);
goto v___jp_552_;
}
else
{
uint8_t v___x_593_; 
v___x_593_ = l_instDecidableEqRat_decEq(v_fst_579_, v_snd_590_);
lean_dec(v_snd_590_);
if (v___x_593_ == 0)
{
lean_dec(v_fst_587_);
lean_dec(v_snd_581_);
lean_dec(v_fst_580_);
lean_dec(v_fst_579_);
lean_dec(v_fst_578_);
lean_dec(v_fst_577_);
lean_dec(v_fst_576_);
lean_dec(v_pi_570_);
lean_dec(v_args_550_);
goto v___jp_552_;
}
else
{
lean_object* v_cU_594_; lean_object* v_cT_595_; lean_object* v_eps_596_; lean_object* v_C0_597_; lean_object* v_tail_598_; lean_object* v_RES_599_; lean_object* v_cU_600_; lean_object* v_cT_601_; lean_object* v_eps_602_; lean_object* v_C0_603_; lean_object* v_tail_604_; lean_object* v_RES_605_; uint8_t v___x_606_; 
v_cU_594_ = lean_ctor_get(v_fst_576_, 0);
v_cT_595_ = lean_ctor_get(v_fst_576_, 1);
v_eps_596_ = lean_ctor_get(v_fst_576_, 2);
v_C0_597_ = lean_ctor_get(v_fst_576_, 3);
v_tail_598_ = lean_ctor_get(v_fst_576_, 4);
v_RES_599_ = lean_ctor_get(v_fst_576_, 5);
lean_inc_ref(v_RES_599_);
v_cU_600_ = lean_ctor_get(v_fst_587_, 0);
lean_inc_ref(v_cU_600_);
v_cT_601_ = lean_ctor_get(v_fst_587_, 1);
lean_inc_ref(v_cT_601_);
v_eps_602_ = lean_ctor_get(v_fst_587_, 2);
lean_inc_ref(v_eps_602_);
v_C0_603_ = lean_ctor_get(v_fst_587_, 3);
lean_inc_ref(v_C0_603_);
v_tail_604_ = lean_ctor_get(v_fst_587_, 4);
lean_inc_ref(v_tail_604_);
v_RES_605_ = lean_ctor_get(v_fst_587_, 5);
lean_inc_ref(v_RES_605_);
lean_dec(v_fst_587_);
v___x_606_ = l_instDecidableEqRat_decEq(v_eps_596_, v_eps_602_);
lean_dec_ref(v_eps_602_);
if (v___x_606_ == 0)
{
lean_dec_ref(v_RES_605_);
lean_dec_ref(v_tail_604_);
lean_dec_ref(v_C0_603_);
lean_dec_ref(v_cT_601_);
lean_dec_ref(v_cU_600_);
lean_dec_ref(v_RES_599_);
lean_dec(v_snd_581_);
lean_dec(v_fst_580_);
lean_dec(v_fst_579_);
lean_dec(v_fst_578_);
lean_dec(v_fst_577_);
lean_dec(v_fst_576_);
lean_dec(v_pi_570_);
lean_dec(v_args_550_);
goto v___jp_552_;
}
else
{
uint8_t v___x_607_; 
v___x_607_ = l_instDecidableEqRat_decEq(v_tail_598_, v_tail_604_);
lean_dec_ref(v_tail_604_);
if (v___x_607_ == 0)
{
lean_dec_ref(v_RES_605_);
lean_dec_ref(v_C0_603_);
lean_dec_ref(v_cT_601_);
lean_dec_ref(v_cU_600_);
lean_dec_ref(v_RES_599_);
lean_dec(v_snd_581_);
lean_dec(v_fst_580_);
lean_dec(v_fst_579_);
lean_dec(v_fst_578_);
lean_dec(v_fst_577_);
lean_dec(v_fst_576_);
lean_dec(v_pi_570_);
lean_dec(v_args_550_);
goto v___jp_552_;
}
else
{
uint8_t v___x_608_; 
v___x_608_ = l_instDecidableEqRat_decEq(v_cU_594_, v_cU_600_);
lean_dec_ref(v_cU_600_);
if (v___x_608_ == 0)
{
lean_dec_ref(v_RES_605_);
lean_dec_ref(v_C0_603_);
lean_dec_ref(v_cT_601_);
lean_dec_ref(v_RES_599_);
lean_dec(v_snd_581_);
lean_dec(v_fst_580_);
lean_dec(v_fst_579_);
lean_dec(v_fst_578_);
lean_dec(v_fst_577_);
lean_dec(v_fst_576_);
lean_dec(v_pi_570_);
lean_dec(v_args_550_);
goto v___jp_552_;
}
else
{
uint8_t v___x_609_; 
v___x_609_ = l_instDecidableEqRat_decEq(v_cT_595_, v_cT_601_);
lean_dec_ref(v_cT_601_);
if (v___x_609_ == 0)
{
lean_dec_ref(v_RES_605_);
lean_dec_ref(v_C0_603_);
lean_dec_ref(v_RES_599_);
lean_dec(v_snd_581_);
lean_dec(v_fst_580_);
lean_dec(v_fst_579_);
lean_dec(v_fst_578_);
lean_dec(v_fst_577_);
lean_dec(v_fst_576_);
lean_dec(v_pi_570_);
lean_dec(v_args_550_);
goto v___jp_552_;
}
else
{
uint8_t v___x_610_; 
v___x_610_ = l_instDecidableEqRat_decEq(v_C0_597_, v_C0_603_);
lean_dec_ref(v_C0_603_);
if (v___x_610_ == 0)
{
lean_dec_ref(v_RES_605_);
lean_dec_ref(v_RES_599_);
lean_dec(v_snd_581_);
lean_dec(v_fst_580_);
lean_dec(v_fst_579_);
lean_dec(v_fst_578_);
lean_dec(v_fst_577_);
lean_dec(v_fst_576_);
lean_dec(v_pi_570_);
lean_dec(v_args_550_);
goto v___jp_552_;
}
else
{
uint8_t v___x_611_; 
v___x_611_ = l_instDecidableEqRat_decEq(v_RES_599_, v_RES_605_);
if (v___x_611_ == 0)
{
lean_dec_ref(v_RES_605_);
lean_dec_ref(v_RES_599_);
lean_dec(v_snd_581_);
lean_dec(v_fst_580_);
lean_dec(v_fst_579_);
lean_dec(v_fst_578_);
lean_dec(v_fst_577_);
lean_dec(v_fst_576_);
lean_dec(v_pi_570_);
lean_dec(v_args_550_);
goto v___jp_552_;
}
else
{
lean_object* v___x_612_; lean_object* v___x_613_; lean_object* v___x_614_; 
v___x_612_ = lean_unsigned_to_nat(2u);
v___x_613_ = l_List_get_x21Internal___redArg(v___x_564_, v_args_550_, v___x_612_);
v___x_614_ = l_IO_FS_lines(v___x_613_);
lean_dec(v___x_613_);
if (lean_obj_tag(v___x_614_) == 0)
{
lean_object* v_a_615_; lean_object* v___x_616_; lean_object* v___x_617_; lean_object* v___x_618_; lean_object* v___x_619_; lean_object* v___x_620_; lean_object* v___x_621_; lean_object* v___x_622_; lean_object* v___x_623_; lean_object* v___x_624_; lean_object* v___x_625_; lean_object* v___x_626_; size_t v_sz_627_; size_t v___x_628_; lean_object* v___x_629_; 
v_a_615_ = lean_ctor_get(v___x_614_, 0);
lean_inc(v_a_615_);
lean_dec_ref_known(v___x_614_, 1);
v___x_616_ = lean_unsigned_to_nat(3u);
v___x_617_ = l_List_get_x21Internal___redArg(v___x_564_, v_args_550_, v___x_616_);
v___x_618_ = lean_string_utf8_byte_size(v___x_617_);
v___x_619_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_619_, 0, v___x_617_);
lean_ctor_set(v___x_619_, 1, v___x_567_);
lean_ctor_set(v___x_619_, 2, v___x_618_);
v___x_620_ = l_String_Slice_toNat_x21(v___x_619_);
lean_dec_ref_known(v___x_619_, 3);
v___x_621_ = lean_unsigned_to_nat(4u);
v___x_622_ = l_List_get_x21Internal___redArg(v___x_564_, v_args_550_, v___x_621_);
v___x_623_ = lean_string_utf8_byte_size(v___x_622_);
v___x_624_ = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(v___x_624_, 0, v___x_622_);
lean_ctor_set(v___x_624_, 1, v___x_567_);
lean_ctor_set(v___x_624_, 2, v___x_623_);
v___x_625_ = l_String_Slice_toNat_x21(v___x_624_);
lean_dec_ref_known(v___x_624_, 3);
v___x_626_ = lean_box(0);
v_sz_627_ = lean_array_size(v_a_615_);
v___x_628_ = ((size_t)0ULL);
v___x_629_ = l___private_Init_Data_Array_Basic_0__Array_forIn_x27Unsafe_loop___at___00main_spec__3(v___x_620_, v___x_625_, v_pi_570_, v_RES_599_, v_RES_605_, v_fst_576_, v_fst_577_, v_fst_578_, v_fst_579_, v_fst_580_, v_snd_581_, v_args_550_, v_a_615_, v_sz_627_, v___x_628_, v___x_626_);
lean_dec(v_a_615_);
lean_dec(v_args_550_);
lean_dec(v_fst_579_);
lean_dec_ref(v_RES_605_);
lean_dec_ref(v_RES_599_);
lean_dec(v___x_625_);
lean_dec(v___x_620_);
if (lean_obj_tag(v___x_629_) == 0)
{
lean_object* v___x_631_; uint8_t v_isShared_632_; uint8_t v_isSharedCheck_636_; 
v_isSharedCheck_636_ = !lean_is_exclusive(v___x_629_);
if (v_isSharedCheck_636_ == 0)
{
lean_object* v_unused_637_; 
v_unused_637_ = lean_ctor_get(v___x_629_, 0);
lean_dec(v_unused_637_);
v___x_631_ = v___x_629_;
v_isShared_632_ = v_isSharedCheck_636_;
goto v_resetjp_630_;
}
else
{
lean_dec(v___x_629_);
v___x_631_ = lean_box(0);
v_isShared_632_ = v_isSharedCheck_636_;
goto v_resetjp_630_;
}
v_resetjp_630_:
{
lean_object* v___x_634_; 
if (v_isShared_632_ == 0)
{
lean_ctor_set(v___x_631_, 0, v___x_626_);
v___x_634_ = v___x_631_;
goto v_reusejp_633_;
}
else
{
lean_object* v_reuseFailAlloc_635_; 
v_reuseFailAlloc_635_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_635_, 0, v___x_626_);
v___x_634_ = v_reuseFailAlloc_635_;
goto v_reusejp_633_;
}
v_reusejp_633_:
{
return v___x_634_;
}
}
}
else
{
return v___x_629_;
}
}
else
{
lean_object* v_a_638_; lean_object* v___x_640_; uint8_t v_isShared_641_; uint8_t v_isSharedCheck_645_; 
lean_dec_ref(v_RES_605_);
lean_dec_ref(v_RES_599_);
lean_dec(v_snd_581_);
lean_dec(v_fst_580_);
lean_dec(v_fst_579_);
lean_dec(v_fst_578_);
lean_dec(v_fst_577_);
lean_dec(v_fst_576_);
lean_dec(v_pi_570_);
lean_dec(v_args_550_);
v_a_638_ = lean_ctor_get(v___x_614_, 0);
v_isSharedCheck_645_ = !lean_is_exclusive(v___x_614_);
if (v_isSharedCheck_645_ == 0)
{
v___x_640_ = v___x_614_;
v_isShared_641_ = v_isSharedCheck_645_;
goto v_resetjp_639_;
}
else
{
lean_inc(v_a_638_);
lean_dec(v___x_614_);
v___x_640_ = lean_box(0);
v_isShared_641_ = v_isSharedCheck_645_;
goto v_resetjp_639_;
}
v_resetjp_639_:
{
lean_object* v___x_643_; 
if (v_isShared_641_ == 0)
{
v___x_643_ = v___x_640_;
goto v_reusejp_642_;
}
else
{
lean_object* v_reuseFailAlloc_644_; 
v_reuseFailAlloc_644_ = lean_alloc_ctor(1, 1, 0);
lean_ctor_set(v_reuseFailAlloc_644_, 0, v_a_638_);
v___x_643_ = v_reuseFailAlloc_644_;
goto v_reusejp_642_;
}
v_reusejp_642_:
{
return v___x_643_;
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
v___jp_552_:
{
lean_object* v___x_553_; lean_object* v___x_554_; 
v___x_553_ = ((lean_object*)(l_main___closed__0));
v___x_554_ = lp_batteries_IO_println___at___00Batteries_Tactic_Lint_lintCore_spec__3(v___x_553_);
if (lean_obj_tag(v___x_554_) == 0)
{
lean_object* v___x_556_; uint8_t v_isShared_557_; uint8_t v_isSharedCheck_562_; 
v_isSharedCheck_562_ = !lean_is_exclusive(v___x_554_);
if (v_isSharedCheck_562_ == 0)
{
lean_object* v_unused_563_; 
v_unused_563_ = lean_ctor_get(v___x_554_, 0);
lean_dec(v_unused_563_);
v___x_556_ = v___x_554_;
v_isShared_557_ = v_isSharedCheck_562_;
goto v_resetjp_555_;
}
else
{
lean_dec(v___x_554_);
v___x_556_ = lean_box(0);
v_isShared_557_ = v_isSharedCheck_562_;
goto v_resetjp_555_;
}
v_resetjp_555_:
{
lean_object* v___x_558_; lean_object* v___x_560_; 
v___x_558_ = lean_box(0);
if (v_isShared_557_ == 0)
{
lean_ctor_set(v___x_556_, 0, v___x_558_);
v___x_560_ = v___x_556_;
goto v_reusejp_559_;
}
else
{
lean_object* v_reuseFailAlloc_561_; 
v_reuseFailAlloc_561_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v_reuseFailAlloc_561_, 0, v___x_558_);
v___x_560_ = v_reuseFailAlloc_561_;
goto v_reusejp_559_;
}
v_reusejp_559_:
{
return v___x_560_;
}
}
}
else
{
return v___x_554_;
}
}
}
}
LEAN_EXPORT lean_object* l_main___boxed(lean_object* v_args_646_, lean_object* v_a_647_){
_start:
{
lean_object* v_res_648_; 
v_res_648_ = _lean_main(v_args_646_);
return v_res_648_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00main_spec__2(lean_object* v_pi_649_, lean_object* v___x_650_, lean_object* v___x_651_, lean_object* v___x_652_, lean_object* v___x_653_, lean_object* v___x_654_, lean_object* v___x_655_, lean_object* v___x_656_, lean_object* v_fst_657_, lean_object* v_fst_658_, lean_object* v_fst_659_, lean_object* v_fst_660_, lean_object* v_fst_661_, lean_object* v_snd_662_, lean_object* v___x_663_, lean_object* v_as_664_, lean_object* v_as_x27_665_, uint8_t v_b_666_, lean_object* v_a_667_){
_start:
{
lean_object* v___x_669_; 
v___x_669_ = l_List_forIn_x27_loop___at___00main_spec__2___redArg(v_pi_649_, v___x_650_, v___x_651_, v___x_652_, v___x_653_, v___x_654_, v___x_655_, v___x_656_, v_fst_657_, v_fst_658_, v_fst_659_, v_fst_660_, v_fst_661_, v_snd_662_, v___x_663_, v_as_x27_665_, v_b_666_);
return v___x_669_;
}
}
LEAN_EXPORT lean_object* l_List_forIn_x27_loop___at___00main_spec__2___boxed(lean_object** _args){
lean_object* v_pi_670_ = _args[0];
lean_object* v___x_671_ = _args[1];
lean_object* v___x_672_ = _args[2];
lean_object* v___x_673_ = _args[3];
lean_object* v___x_674_ = _args[4];
lean_object* v___x_675_ = _args[5];
lean_object* v___x_676_ = _args[6];
lean_object* v___x_677_ = _args[7];
lean_object* v_fst_678_ = _args[8];
lean_object* v_fst_679_ = _args[9];
lean_object* v_fst_680_ = _args[10];
lean_object* v_fst_681_ = _args[11];
lean_object* v_fst_682_ = _args[12];
lean_object* v_snd_683_ = _args[13];
lean_object* v___x_684_ = _args[14];
lean_object* v_as_685_ = _args[15];
lean_object* v_as_x27_686_ = _args[16];
lean_object* v_b_687_ = _args[17];
lean_object* v_a_688_ = _args[18];
lean_object* v___y_689_ = _args[19];
_start:
{
uint8_t v_b_boxed_690_; lean_object* v_res_691_; 
v_b_boxed_690_ = lean_unbox(v_b_687_);
v_res_691_ = l_List_forIn_x27_loop___at___00main_spec__2(v_pi_670_, v___x_671_, v___x_672_, v___x_673_, v___x_674_, v___x_675_, v___x_676_, v___x_677_, v_fst_678_, v_fst_679_, v_fst_680_, v_fst_681_, v_fst_682_, v_snd_683_, v___x_684_, v_as_685_, v_as_x27_686_, v_b_boxed_690_, v_a_688_);
lean_dec(v_as_x27_686_);
lean_dec(v_as_685_);
lean_dec_ref(v_fst_681_);
lean_dec_ref(v___x_677_);
lean_dec_ref(v___x_676_);
lean_dec_ref(v___x_675_);
return v_res_691_;
}
}
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_erdos883_Erdos883_AsymSpec(uint8_t builtin);
lean_object* initialize_erdos883_Erdos883_AsymBoxCertP0(uint8_t builtin);
lean_object* initialize_erdos883_Erdos883_AsymBoxCertP1(uint8_t builtin);
lean_object* initialize_erdos883_Erdos883_AsymBoxCertP2(uint8_t builtin);
lean_object* initialize_erdos883_Erdos883_AsymBoxCertP3(uint8_t builtin);
lean_object* initialize_erdos883_Erdos883_AsymBoxCertP4(uint8_t builtin);
void lean_initialize();
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_KEval(uint8_t builtin) {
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
res = initialize_erdos883_Erdos883_AsymBoxCertP0(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_erdos883_Erdos883_AsymBoxCertP1(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_erdos883_Erdos883_AsymBoxCertP2(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_erdos883_Erdos883_AsymBoxCertP3(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_erdos883_Erdos883_AsymBoxCertP4(builtin);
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
  res = initialize_KEval(1 /* builtin */);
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
