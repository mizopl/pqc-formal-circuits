// mlkem_compress1_strict_and11_ad5.v — Synthesizable XAG Boolean Circuit (11 AND, AD=5, 29 XOR, 47 total gates)
// Domain: strict [0,4095]
// Formally verified in pure-kernel Lean 4.36.0 (0 sorryAx, 0 custom axioms). MIT License.
module mlkem_compress1_strict_and11_ad5 (
    input  wire [11:0] x,
    output wire [0:0] y
);
    wire [58:0] w;
    assign w[0] = x[0];
    assign w[1] = x[1];
    assign w[2] = x[2];
    assign w[3] = x[3];
    assign w[4] = x[4];
    assign w[5] = x[5];
    assign w[6] = x[6];
    assign w[7] = x[7];
    assign w[8] = x[8];
    assign w[9] = x[9];
    assign w[10] = x[10];
    assign w[11] = x[11];
    assign w[12] = ~w[0];
    assign w[13] = ~w[1];
    assign w[14] = ~w[2];
    assign w[15] = ~w[3];
    assign w[16] = ~w[4];
    assign w[17] = ~w[5];
    assign w[18] = w[12] & w[13];
    assign w[19] = w[14] & w[15];
    assign w[20] = w[16] & w[17];
    assign w[21] = w[18] & w[19];
    assign w[22] = w[21] & w[20];
    assign w[23] = ~w[22];
    assign w[24] = w[8] ^ w[9];
    assign w[25] = w[24] ^ w[10];
    assign w[26] = w[25] ^ w[11];
    assign w[27] = w[26] & w[8];
    assign w[28] = w[7] ^ w[9];
    assign w[29] = w[28] ^ w[10];
    assign w[30] = w[9] ^ w[11];
    assign w[31] = w[29] & w[30];
    assign w[32] = w[9] ^ w[10];
    assign w[33] = w[9] ^ w[31];
    assign w[34] = w[32] & w[33];
    assign w[35] = w[6] ^ w[7];
    assign w[36] = w[35] ^ w[9];
    assign w[37] = w[6] ^ w[7];
    assign w[38] = w[37] ^ w[8];
    assign w[39] = w[38] ^ w[9];
    assign w[40] = w[39] ^ w[27];
    assign w[41] = w[36] & w[40];
    assign w[42] = w[6] ^ w[23];
    assign w[43] = w[42] ^ w[31];
    assign w[44] = w[43] ^ w[41];
    assign w[45] = w[7] ^ w[10];
    assign w[46] = w[45] ^ w[11];
    assign w[47] = w[46] ^ w[23];
    assign w[48] = w[44] & w[47];
    assign w[49] = w[34] ^ w[48];
    assign w[50] = w[8] ^ w[9];
    assign w[51] = w[50] ^ w[10];
    assign w[52] = w[51] ^ w[11];
    assign w[53] = w[52] ^ w[27];
    assign w[54] = w[53] ^ w[31];
    assign w[55] = w[49] & w[54];
    assign w[56] = w[10] ^ w[11];
    assign w[57] = w[56] ^ w[34];
    assign w[58] = w[57] ^ w[55];
    assign y[0] = w[58];
endmodule
