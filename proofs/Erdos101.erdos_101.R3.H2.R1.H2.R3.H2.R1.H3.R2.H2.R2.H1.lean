import OMAReductions.R_Erdos101_erdos_101_R3_H2_R1_H2_R3_H2_R1_H3_R2_H2_R2

-- Step Erdos101.erdos_101.R3.H2.R1.H2.R3.H2.R1.H3.R2.H2.R2.H1: hypothesis H1 of reduction Erdos101.erdos_101.R3.H2.R1.H2.R3.H2.R1.H3.R2.H2.R2
-- Credit: @goncalomsdias
-- The parent reduction already proves this hypothesis as the lemma `marking_proved`.

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R3_H2_R1_H3_R2_H2_R2.H1 :=
  OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R3_H2_R1_H3_R2_H2_R2.marking_proved
