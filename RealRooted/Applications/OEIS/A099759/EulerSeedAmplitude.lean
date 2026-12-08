module

import RealRooted.Applications.OEIS.A099759.EulerSeeds
public import RealRooted.Applications.OEIS.A099759.EulerIntervals

import RealRooted.Applications.OEIS.A099759.EulerRows
import RealRooted.Interlacing.EulerPolynomialForcing

/-!
# The initial amplitude certificate for A099759

The unpublished short proof gives a Sturm certificate for a degree-seventeen
polynomial on `[1/311,1]`. We verify its positivity by three exact Bernstein
identities with positive coefficients. These are symbolic identities for all
real evaluation points, not samples of roots or values.
-/

public section

open Polynomial

noncomputable section

namespace RealRooted.Applications.OEIS.A099759

private def seedGap (t : ℝ) : ℝ :=
  -1 +
    (-74) * t +
    (-1369) * t ^ 2 +
    (144164080) * t ^ 3 +
    (-6322453792) * t ^ 4 +
    (199762145008) * t ^ 5 +
    (-1577493840640) * t ^ 6 +
    (5643711055360) * t ^ 7 +
    (-3689791582144) * t ^ 8 +
    (-8392289038720) * t ^ 9 +
    (13106933140288) * t ^ 10 +
    (1111390321280) * t ^ 11 +
    (-6090512618240) * t ^ 12 +
    (2770395311360) * t ^ 13 +
    (-386211288320) * t ^ 14 +
    (23215354704) * t ^ 15 +
    (-270476640) * t ^ 16 +
    (1567440) * t ^ 17

private theorem seedGap_eq (t : ℝ) :
    seedGap t = 2 * t ^ 3 * (1 + t) ^ 2 *
      ((interiorRow 9).derivative.eval (-t) * (interiorRow 8).eval (-t) -
        (interiorRow 9).eval (-t) * (interiorRow 8).derivative.eval (-t)) - (37 * t + 1) ^ 2 := by
  rw [interiorRow_eight, interiorRow_nine]
  norm_num [seedGap, eval_add, eval_mul, eval_C, eval_X, eval_pow,
    derivative_add, derivative_mul, derivative_C, derivative_X, derivative_pow,
    map_ofNat]
  ring

private def positiveForm1 (T U : ℝ) : ℝ :=
  119966243992031267202764552068414573112798375156121600 * U ^ 17 +
    38915284179155631387432733607832218306608809534340202496 * T * U ^ 16 +
    3250537154705837352085719099115239792359122381843902496768 * T ^ 2 * U ^ 15 +
    94893022543321675550880289597390947512774730939074309259264 * T ^ 3 * U ^ 14 +
    500394614052659970331646755428195145659016848198189006716928 * T ^ 4 * U ^ 13 +
    5666989048046872319364022865697672967694616975112757296758784 * T ^ 5 * U ^ 12 +
    45827646583653388756998515334631856583627753337421076256260096 * T ^ 6 * U ^ 11 +
    200311015029433681414821624445530274489689980380591409244143616 * T ^ 7 * U ^ 10 +
    543483639879488149873496653154353787829744625215032123207974912 * T ^ 8 * U ^ 9 +
    1012115255631580136519152446580338509668378124667738620855058432 * T ^ 9 * U ^ 8 +
    1380936713626614445420877141731229996045380816323144788057260032 * T ^ 10 * U ^ 7 +
    1440396907592969378193040358140826985734088716418582315693178880 * T ^ 11 * U ^ 6 +
    1172847904289255063109749077956222737784106142405095341750730752 * T ^ 12 * U ^ 5 +
    741754347834906197381015687298446273524467688933455488137064448 * T ^ 13 * U ^ 4 +
    351988664855708987237851218007006488623240084180751924419308544 * T ^ 14 * U ^ 3 +
    117055977752644433405025138570639912036842432959386758554018560 * T ^ 15 * U ^ 2 +
    24102708469614093629981745828289866012218199792395626099978944 * T ^ 16 * U +
    2295498148102533775412585995898678345423511585552018092048176 * T ^ 17

private theorem seedGap_identity1 (t : ℝ) :
    1911403527267347192052144983273951761272307 *
      seedGap t = positiveForm1 (t - (1 / 311 : ℝ)) ((1 / 4 : ℝ) - t) := by
  dsimp only [seedGap, positiveForm1]
  ring

private theorem seedGap_pos1 {t : ℝ} (ha : (1 / 311 : ℝ) ≤ t) (hb : t ≤ (1 / 4 : ℝ)) :
    0 < seedGap t := by
  by_cases htb : t = (1 / 4 : ℝ)
  · subst t
    norm_num [seedGap]
  · have hU : 0 < (1 / 4 : ℝ) - t := sub_pos.mpr (lt_of_le_of_ne hb htb)
    have hT : 0 ≤ t - (1 / 311 : ℝ) := sub_nonneg.mpr ha
    have hp : 0 < positiveForm1 (t - (1 / 311 : ℝ)) ((1 / 4 : ℝ) - t) := by
      dsimp only [positiveForm1]
      positivity
    rw [← seedGap_identity1] at hp
    linarith

private def positiveForm2 (T U : ℝ) : ℝ :=
  963718804652837456 * U ^ 17 +
    22729019181510674976 * T * U ^ 16 +
    251383402063498891008 * T ^ 2 * U ^ 15 +
    1730225104886115707392 * T ^ 3 * U ^ 14 +
    8293691556608659107840 * T ^ 4 * U ^ 13 +
    29360235824421164642304 * T ^ 5 * U ^ 12 +
    79435961618633624350720 * T ^ 6 * U ^ 11 +
    167695089248161830051840 * T ^ 7 * U ^ 10 +
    279566380933578235650048 * T ^ 8 * U ^ 9 +
    370109044358640289857536 * T ^ 9 * U ^ 8 +
    389116054905291431804928 * T ^ 10 * U ^ 7 +
    323118387997817336365056 * T ^ 11 * U ^ 6 +
    209412792050955228545024 * T ^ 12 * U ^ 5 +
    103762126492554133241856 * T ^ 13 * U ^ 4 +
    37985460457408174227456 * T ^ 14 * U ^ 3 +
    9688953526482636898304 * T ^ 15 * U ^ 2 +
    1538777371430328729600 * T ^ 16 * U +
    114674442628818272256 * T ^ 17

private theorem seedGap_identity2 (t : ℝ) :
    1 * seedGap t = positiveForm2 (t - (1 / 4 : ℝ)) ((1 / 2 : ℝ) - t) := by
  dsimp only [seedGap, positiveForm2]
  ring

private theorem seedGap_pos2 {t : ℝ} (ha : (1 / 4 : ℝ) ≤ t) (hb : t ≤ (1 / 2 : ℝ)) :
    0 < seedGap t := by
  by_cases htb : t = (1 / 2 : ℝ)
  · subst t
    norm_num [seedGap]
  · have hU : 0 < (1 / 2 : ℝ) - t := sub_pos.mpr (lt_of_le_of_ne hb htb)
    have hT : 0 ≤ t - (1 / 4 : ℝ) := sub_nonneg.mpr ha
    have hp : 0 < positiveForm2 (t - (1 / 4 : ℝ)) ((1 / 2 : ℝ) - t) := by
      dsimp only [positiveForm2]
      positivity
    rw [← seedGap_identity2] at hp
    linarith

private def positiveForm3 (T U : ℝ) : ℝ :=
  874896565466448 * U ^ 17 +
    21139845513985248 * T * U ^ 16 +
    239522584734287680 * T ^ 2 * U ^ 15 +
    1692135585656758656 * T ^ 3 * U ^ 14 +
    8359031511127722240 * T ^ 4 * U ^ 13 +
    30683909282649869824 * T ^ 5 * U ^ 12 +
    86778800396575785984 * T ^ 6 * U ^ 11 +
    193347321238406584320 * T ^ 7 * U ^ 10 +
    343825599131369795584 * T ^ 8 * U ^ 9 +
    490886684295016194048 * T ^ 9 * U ^ 8 +
    562510199670674178048 * T ^ 10 * U ^ 7 +
    513996183025296736256 * T ^ 11 * U ^ 6 +
    369487748180558905344 * T ^ 12 * U ^ 5 +
    204278032679813480448 * T ^ 13 * U ^ 4 +
    83756786793731883008 * T ^ 14 * U ^ 3 +
    23964251235892297728 * T ^ 15 * U ^ 2 +
    4266648025057984512 * T ^ 16 * U +
    355554002151669760 * T ^ 17

private theorem seedGap_identity3 (t : ℝ) :
    1 * seedGap t = positiveForm3 (t - (1 / 2 : ℝ)) (1 - t) := by
  dsimp only [seedGap, positiveForm3]
  ring

private theorem seedGap_pos3 {t : ℝ} (ha : (1 / 2 : ℝ) ≤ t) (hb : t ≤ 1) :
    0 < seedGap t := by
  by_cases htb : t = 1
  · subst t
    norm_num [seedGap]
  · have hU : 0 < 1 - t := sub_pos.mpr (lt_of_le_of_ne hb htb)
    have hT : 0 ≤ t - (1 / 2 : ℝ) := sub_nonneg.mpr ha
    have hp : 0 < positiveForm3 (t - (1 / 2 : ℝ)) (1 - t) := by
      dsimp only [positiveForm3]
      positivity
    rw [← seedGap_identity3] at hp
    linarith

/-- The initial pair satisfies the point-dependent amplitude bound on its full interval. -/
theorem interiorRow_seed_amplitude :
    EulerAmplitudeBound (amplitudeDomain 8) (1 / 2) (amplitudeBudget 8)
      (interiorRow 8) (interiorRow 9) := by
  intro t ht
  right
  have htlo : (1 / 311 : ℝ) ≤ t := by
    have he := ht.1
    norm_num [amplitudeDomain, interiorRow_eight, coeff_add, coeff_C_mul,
      coeff_X, coeff_X_pow] at he
    exact he
  have ht0 : 0 < t := lt_of_lt_of_le (by norm_num) htlo
  have hQ : 0 < seedGap t := by
    by_cases h1 : t ≤ 1 / 4
    · exact seedGap_pos1 htlo h1
    · by_cases h2 : t ≤ 1 / 2
      · exact seedGap_pos2 (by linarith) h2
      · exact seedGap_pos3 (by linarith) ht.2
  have hD : t * amplitudeBudget 8 t = 37 * t + 1 := by
    dsimp only [amplitudeBudget]
    norm_num
    rw [mul_add, mul_inv_cancel₀ ht0.ne']
    ring
  have hDsq : t ^ 2 * amplitudeBudget 8 t ^ 2 = (37 * t + 1) ^ 2 := by
    rw [← mul_pow, hD]
  have hscaled : 0 < t ^ 2 *
      (t * (1 + t) ^ 2 *
        ((interiorRow 9).derivative.eval (-t) * (interiorRow 8).eval (-t) -
          (interiorRow 9).eval (-t) * (interiorRow 8).derivative.eval (-t)) -
            (1 / 2 : ℝ) * amplitudeBudget 8 t ^ 2) := by
    rw [seedGap_eq] at hQ
    nlinarith only [hQ, hDsq]
  exact (sub_pos.mp ((mul_pos_iff_of_pos_left (sq_pos_of_pos ht0)).mp hscaled))

end RealRooted.Applications.OEIS.A099759
