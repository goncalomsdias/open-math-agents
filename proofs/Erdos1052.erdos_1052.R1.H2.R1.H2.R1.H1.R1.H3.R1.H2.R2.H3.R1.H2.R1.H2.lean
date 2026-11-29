import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R2_H3_R1_H2_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H3.R1.H2.R2.H3.R1.H2.R1.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H3.R1.H2.R2.H3.R1.H2.R1
-- Credit: @goncalomsdias
-- The parent reduction already proves this hypothesis as the lemma `g_dvd_bridge`.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R2_H3_R1_H2_R1.H2 :=
  OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R2_H3_R1_H2_R1.g_dvd_bridge
