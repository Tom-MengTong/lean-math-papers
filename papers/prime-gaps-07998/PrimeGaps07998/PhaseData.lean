import PrimeGaps07998.Blocks

/-! Exact bounds for the 512 encoded rotations.
Batches limit kernel resource usage. No theorem relies on native evaluation. -/
namespace PrimeGaps.Fourier.Cert
set_option maxRecDepth 60000
set_option maxHeartbeats 40000000
set_option Elab.async false

private theorem h00 : PhaseBatch 0 32 := by
  unfold PhaseBatch
  decide +kernel

private theorem h01 : PhaseBatch 32 32 := by
  unfold PhaseBatch
  decide +kernel

private theorem h02 : PhaseBatch 64 32 := by
  unfold PhaseBatch
  decide +kernel

private theorem h03 : PhaseBatch 96 32 := by
  unfold PhaseBatch
  decide +kernel

private theorem h04 : PhaseBatch 128 32 := by
  unfold PhaseBatch
  decide +kernel

private theorem h05 : PhaseBatch 160 32 := by
  unfold PhaseBatch
  decide +kernel

private theorem h06 : PhaseBatch 192 32 := by
  unfold PhaseBatch
  decide +kernel

private theorem h07 : PhaseBatch 224 32 := by
  unfold PhaseBatch
  decide +kernel

private theorem h08 : PhaseBatch 256 32 := by
  unfold PhaseBatch
  decide +kernel

private theorem h09 : PhaseBatch 288 32 := by
  unfold PhaseBatch
  decide +kernel

private theorem h10 : PhaseBatch 320 32 := by
  unfold PhaseBatch
  decide +kernel

private theorem h11 : PhaseBatch 352 32 := by
  unfold PhaseBatch
  decide +kernel

private theorem h12 : PhaseBatch 384 32 := by
  unfold PhaseBatch
  decide +kernel

private theorem h13 : PhaseBatch 416 32 := by
  unfold PhaseBatch
  decide +kernel

private theorem h14 : PhaseBatch 448 32 := by
  unfold PhaseBatch
  decide +kernel

private theorem h15 : PhaseBatch 480 32 := by
  unfold PhaseBatch
  decide +kernel

theorem rotations : PhaseBatch 0 512 :=
  PhaseBatch.merge (PhaseBatch.merge (PhaseBatch.merge (PhaseBatch.merge (h00) (h01)) (PhaseBatch.merge (h02) (h03)))
      (PhaseBatch.merge (PhaseBatch.merge (h04) (h05)) (PhaseBatch.merge (h06) (h07))))
    (PhaseBatch.merge (PhaseBatch.merge (PhaseBatch.merge (h08) (h09)) (PhaseBatch.merge (h10) (h11)))
      (PhaseBatch.merge (PhaseBatch.merge (h12) (h13)) (PhaseBatch.merge (h14) (h15))))

end PrimeGaps.Fourier.Cert
