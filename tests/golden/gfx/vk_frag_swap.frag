// Fixture for gfx_vk_target_fragment_file: swaps red and blue.
// vk_frag_swap.spv beside this file is the compiled SPIR-V
// (hand-assembled; regenerate with:
//  glslangValidator -V vk_frag_swap.frag -o vk_frag_swap.spv).
#version 450
layout(location = 0) in vec4 color;
layout(location = 0) out vec4 outColor;
void main() { outColor = vec4(color.b, color.g, color.r, color.a); }
