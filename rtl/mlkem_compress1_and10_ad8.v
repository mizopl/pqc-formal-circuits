// mlkem_compress1_and10_ad8.v — Synthesizable XAG Boolean Circuit (10 AND, AD=8, 7 XOR, 26 total gates)
// Domain: strict [0,4095] & careset [0,3328]; MC=10 exact
// Formally verified in pure-kernel Lean 4.36.0 (0 sorryAx, 0 custom axioms). MIT License.
module mlkem_compress1_and10_ad8 (
    input  wire [11:0] x,
    output wire [0:0] y
);
    wire [37:0] w;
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
    assign w[24] = w[6] & w[23];
    assign w[25] = ~w[11];
    assign w[26] = w[7] ^ w[25];
    assign w[27] = w[24] ^ w[25];
    assign w[28] = w[26] & w[27];
    assign w[29] = w[28] ^ w[25];
    assign w[30] = w[8] & w[29];
    assign w[31] = w[9] ^ w[11];
    assign w[32] = w[30] ^ w[11];
    assign w[33] = w[31] & w[32];
    assign w[34] = ~w[10];
    assign w[35] = w[33] ^ w[25];
    assign w[36] = w[34] & w[35];
    assign w[37] = w[36] ^ w[25];
    assign y[0] = w[37];
endmodule
