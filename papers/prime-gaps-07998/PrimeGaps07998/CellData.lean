import PrimeGaps07998.Blocks

/-! Exact upper charges for all 128 cells in the half period.
Batches limit kernel resource usage. No theorem relies on native evaluation. -/
namespace PrimeGaps.Fourier.Cert
set_option maxRecDepth 60000
set_option maxHeartbeats 40000000
set_option Elab.async false

private theorem h00 : Bill 0 4 737851417 := by
  unfold Bill
  decide +kernel

private theorem h01 : Bill 4 4 11595468 := by
  unfold Bill
  decide +kernel

private theorem h02 : Bill 8 4 149715 := by
  unfold Bill
  decide +kernel

private theorem h03 : Bill 12 4 330 := by
  unfold Bill
  decide +kernel

private theorem h04 : Bill 16 4 3 := by
  unfold Bill
  decide +kernel

private theorem h05 : Bill 20 4 2 := by
  unfold Bill
  decide +kernel

private theorem h06 : Bill 24 4 2 := by
  unfold Bill
  decide +kernel

private theorem h07 : Bill 28 4 1 := by
  unfold Bill
  decide +kernel

private theorem h08 : Bill 32 4 1 := by
  unfold Bill
  decide +kernel

private theorem h09 : Bill 36 4 1 := by
  unfold Bill
  decide +kernel

private theorem h10 : Bill 40 4 1 := by
  unfold Bill
  decide +kernel

private theorem h11 : Bill 44 4 1 := by
  unfold Bill
  decide +kernel

private theorem h12 : Bill 48 4 1 := by
  unfold Bill
  decide +kernel

private theorem h13 : Bill 52 4 1 := by
  unfold Bill
  decide +kernel

private theorem h14 : Bill 56 4 1 := by
  unfold Bill
  decide +kernel

private theorem h15 : Bill 60 4 1 := by
  unfold Bill
  decide +kernel

private theorem h16 : Bill 64 4 1 := by
  unfold Bill
  decide +kernel

private theorem h17 : Bill 68 4 1 := by
  unfold Bill
  decide +kernel

private theorem h18 : Bill 72 4 1 := by
  unfold Bill
  decide +kernel

private theorem h19 : Bill 76 4 1 := by
  unfold Bill
  decide +kernel

private theorem h20 : Bill 80 4 1 := by
  unfold Bill
  decide +kernel

private theorem h21 : Bill 84 4 1 := by
  unfold Bill
  decide +kernel

private theorem h22 : Bill 88 4 1 := by
  unfold Bill
  decide +kernel

private theorem h23 : Bill 92 4 1 := by
  unfold Bill
  decide +kernel

private theorem h24 : Bill 96 4 1 := by
  unfold Bill
  decide +kernel

private theorem h25 : Bill 100 4 1 := by
  unfold Bill
  decide +kernel

private theorem h26 : Bill 104 4 1 := by
  unfold Bill
  decide +kernel

private theorem h27 : Bill 108 4 1 := by
  unfold Bill
  decide +kernel

private theorem h28 : Bill 112 4 1 := by
  unfold Bill
  decide +kernel

private theorem h29 : Bill 116 4 1 := by
  unfold Bill
  decide +kernel

private theorem h30 : Bill 120 4 1 := by
  unfold Bill
  decide +kernel

private theorem h31 : Bill 124 4 1 := by
  unfold Bill
  decide +kernel

theorem cells : Bill 0 128 749596962 := by
  have r1_0 : Bill 0 8 749446885 := @Bill.merge 0 4 4 737851417 11595468 h00 h01
  have r1_1 : Bill 8 8 150045 := @Bill.merge 8 4 4 149715 330 h02 h03
  have r1_2 : Bill 16 8 5 := @Bill.merge 16 4 4 3 2 h04 h05
  have r1_3 : Bill 24 8 3 := @Bill.merge 24 4 4 2 1 h06 h07
  have r1_4 : Bill 32 8 2 := @Bill.merge 32 4 4 1 1 h08 h09
  have r1_5 : Bill 40 8 2 := @Bill.merge 40 4 4 1 1 h10 h11
  have r1_6 : Bill 48 8 2 := @Bill.merge 48 4 4 1 1 h12 h13
  have r1_7 : Bill 56 8 2 := @Bill.merge 56 4 4 1 1 h14 h15
  have r1_8 : Bill 64 8 2 := @Bill.merge 64 4 4 1 1 h16 h17
  have r1_9 : Bill 72 8 2 := @Bill.merge 72 4 4 1 1 h18 h19
  have r1_10 : Bill 80 8 2 := @Bill.merge 80 4 4 1 1 h20 h21
  have r1_11 : Bill 88 8 2 := @Bill.merge 88 4 4 1 1 h22 h23
  have r1_12 : Bill 96 8 2 := @Bill.merge 96 4 4 1 1 h24 h25
  have r1_13 : Bill 104 8 2 := @Bill.merge 104 4 4 1 1 h26 h27
  have r1_14 : Bill 112 8 2 := @Bill.merge 112 4 4 1 1 h28 h29
  have r1_15 : Bill 120 8 2 := @Bill.merge 120 4 4 1 1 h30 h31
  have r2_0 : Bill 0 16 749596930 := @Bill.merge 0 8 8 749446885 150045 r1_0 r1_1
  have r2_1 : Bill 16 16 8 := @Bill.merge 16 8 8 5 3 r1_2 r1_3
  have r2_2 : Bill 32 16 4 := @Bill.merge 32 8 8 2 2 r1_4 r1_5
  have r2_3 : Bill 48 16 4 := @Bill.merge 48 8 8 2 2 r1_6 r1_7
  have r2_4 : Bill 64 16 4 := @Bill.merge 64 8 8 2 2 r1_8 r1_9
  have r2_5 : Bill 80 16 4 := @Bill.merge 80 8 8 2 2 r1_10 r1_11
  have r2_6 : Bill 96 16 4 := @Bill.merge 96 8 8 2 2 r1_12 r1_13
  have r2_7 : Bill 112 16 4 := @Bill.merge 112 8 8 2 2 r1_14 r1_15
  have r3_0 : Bill 0 32 749596938 := @Bill.merge 0 16 16 749596930 8 r2_0 r2_1
  have r3_1 : Bill 32 32 8 := @Bill.merge 32 16 16 4 4 r2_2 r2_3
  have r3_2 : Bill 64 32 8 := @Bill.merge 64 16 16 4 4 r2_4 r2_5
  have r3_3 : Bill 96 32 8 := @Bill.merge 96 16 16 4 4 r2_6 r2_7
  have r4_0 : Bill 0 64 749596946 := @Bill.merge 0 32 32 749596938 8 r3_0 r3_1
  have r4_1 : Bill 64 64 16 := @Bill.merge 64 32 32 8 8 r3_2 r3_3
  have r5_0 : Bill 0 128 749596962 := @Bill.merge 0 64 64 749596946 16 r4_0 r4_1
  exact r5_0

end PrimeGaps.Fourier.Cert
