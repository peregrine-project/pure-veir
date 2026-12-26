/* the first emitter development: the layout facts the emitter uses, as lean.h (v4.36.0) gives them.
   Build: clang -DNDEBUG -I <toolchain>/include layout.c -o layout && ./layout
   Every line is "name value"; layout_lean.txt has the same lines from the emitter. */
#include <lean/lean.h>
#include <stdio.h>
#include <stddef.h>
#include <string.h>

static _Alignas(16) unsigned char buf[256];

static unsigned long long header_word(unsigned tag, unsigned other) {
  memset(buf, 0, sizeof buf);
  lean_object *o = (lean_object *)buf;
  lean_set_st_header(o, tag, other);
  o->m_rc = 0;                  /* persistent, as the emitter writes */
  unsigned long long w; memcpy(&w, buf, 8);
  return w;
}

int main(void) {
  printf("sizeof_lean_object %zu\n", sizeof(lean_object));
  printf("header_tag_byte %d\n", (int)({ memset(buf,0,8); lean_set_st_header((lean_object*)buf, 0xAB, 0); int k=-1; for (int i=0;i<8;i++) if (buf[i]==0xAB) k=i; k; }));
  printf("header_other_byte %d\n", (int)({ memset(buf,0,8); lean_set_st_header((lean_object*)buf, 0, 0xCD); int k=-1; for (int i=0;i<8;i++) if (buf[i]==0xCD) k=i; k; }));
  printf("header_word_7_3 %llu\n", header_word(7, 3));
  printf("header_word_243_2 %llu\n", header_word(243, 2));
  printf("header_word_closure %llu\n", header_word(LeanClosure, 0));
  printf("ctor_obj_off_0 %zu\n", offsetof(lean_ctor_object, m_objs));
  printf("ctor_obj_off_3 %zu\n", (size_t)((char*)&((lean_ctor_object*)buf)->m_objs[3] - (char*)buf));
  /* lean_ctor_set_usize(o, i, v) writes at lean_ctor_obj_cptr(o) + i words */
  { lean_object *o = (lean_object*)buf; memset(buf,0,sizeof buf); lean_set_st_header(o,0,2);
    lean_ctor_set_usize(o, 2, (size_t)0x1122334455667788ULL);
    int k=-1; for (int i=0;i<200;i++) if (buf[i]==0x88) { k=i; break; }
    printf("usize_off_2 %d\n", k); }
  /* lean_ctor_set_uint8(o, 8*n + off, v), with n = num_objs + usize fields */
  { lean_object *o = (lean_object*)buf; memset(buf,0,sizeof buf); lean_set_st_header(o,0,2);
    lean_ctor_set_uint8(o, sizeof(size_t)*3 + 5, 0x5A);
    int k=-1; for (int i=0;i<200;i++) if (buf[i]==0x5A) { k=i; break; }
    printf("scalar_off_3_5 %d\n", k); }
  { lean_object *o = (lean_object*)buf; memset(buf,0,sizeof buf); lean_set_st_header(o,0,1);
    lean_ctor_set_uint32(o, sizeof(size_t)*1 + 4, 0xA1B2C3D4u);
    int k=-1; for (int i=0;i<200;i++) if (buf[i]==0xD4) { k=i; break; }
    printf("scalar_off_1_4 %d\n", k); }
  printf("closure_fun_off %zu\n", offsetof(lean_closure_object, m_fun));
  printf("closure_arity_off %zu\n", offsetof(lean_closure_object, m_arity));
  printf("closure_num_fixed_off %zu\n", offsetof(lean_closure_object, m_num_fixed));
  printf("closure_objs_off_0 %zu\n", offsetof(lean_closure_object, m_objs));
  printf("closure_objs_off_2 %zu\n", (size_t)((char*)&((lean_closure_object*)buf)->m_objs[2] - (char*)buf));
  printf("closure_tag %d\n", LeanClosure);
  printf("box_5 %zu\n", (size_t)lean_box(5));
  printf("max_ctor_tag %d\n", LeanMaxCtorTag);
  /* lean_alloc_ctor(tag, num_objs, scalar_sz) allocates sizeof(lean_ctor_object) + 8*num_objs + scalar_sz */
  printf("ctor_bytes_2_1_3 %zu\n", sizeof(lean_ctor_object) + sizeof(void*)*2 + sizeof(size_t)*1 + 3);
  printf("box_uint64_bytes %zu\n", sizeof(lean_ctor_object) + sizeof(uint64_t));
  return 0;
}
