module

public import DCH.Hull.ChartEpochPoints
import Mathlib.Tactic

/-! The level reset and the handoff of the old allocation and live
lists follow from the private header. No array scan or heap copying
is hidden in the preparation of the insertion loop. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch
open PointerMachine HeapFrame Parametric
open scoped Classical

variable {K : ℕ} {S : ℕ → Type} {E : ℕ → ℕ} {U : EpochUpdates S E}
  {A : View S} {P : PointProgram S K}

theorem Points.seed (ok : Points U A P) (empty : ∀ j, 256≤j → A (U.init (j+1)).ret ∅ .nil) :
    Seed U A (P.program U) where
  initial := ok.start
  size := ok.size
  insert := by
    intro j a cr s own frame union dis ready p big room fresh arg
    obtain ⟨t,after,y,k,go,heap,apart,post,cost,_⟩ :=
      ok.insert s union dis ready p big room fresh arg
    exact ⟨t,after,y,k,go,heap,apart,post,cost.trans (Nat.add_le_add_left
      (Nat.mul_le_mul_right _ (Nat.le_add_right P.slack 4)) _),trivial⟩
  remove := by
    intro j a cr s own frame union dis ready n fit space p big live arg
    let v := U.erase a p big live
    obtain ⟨t,after,y,k,go,heap,apart,post,cost,_⟩ :=
      ok.remove s union dis ready (lt_of_le_of_lt fit space) p big live arg
    obtain ⟨z,heads,same,keep,points,records⟩ := P.header.heads_runs t
    have run := Routine.seq_runs (port 0) go heads
    refine ⟨z,after,y,k+1+3,run.mono le_rfl (max_le le_rfl go.output_size),
      same.trans heap,apart,?_,?_,?_⟩
    · rw [keep];exact post
    · change _≤_+(P.slack+4)*(j+1)
      rw [Nat.add_mul]
      omega
    · intro _
      obtain ⟨nd,seen,_⟩ := U.scan_ok v.ret big
      have lines : U.lines v.ret=(U.lines a).erase p := (U.erase_ok a p big live).2.1
      have stored : P.header.Stored j (U.scan v.ret).ret ⟨t.extra,after⟩ := post.private_.2
      obtain ⟨xs,spine,uniq,all_,first⟩ := stored.records
      exact ⟨⟨_,by rw [points];exact stored.entries,nd,seen.trans lines⟩,
        xs,spine,uniq,all_,records.trans first⟩
  prepare := by
    intro j a cr s own frame union dis ready big enough
    have stored : P.header.Stored j (U.scan a).ret ⟨s.extra,own⟩ := ready.private_.2
    obtain ⟨t,go,heap,zero,num,points,records⟩ :=
      P.header.prepare_runs s stored.exponent stored.number
    have cap : own.keys.card≤(P.program U).room j := ok.size big enough ready
    have fit : s.size≤(P.program U).room j+frame.keys.card := by
      unfold Store.size
      rw [union,Finmap.keys_union]
      exact (Finset.card_union_le ..).trans (Nat.add_le_add_right cap _)
    obtain ⟨xs,spine,uniq,all_,first⟩ := stored.records
    refine ⟨t,∅,own,0,2*K+20,go.mono le_rfl fit,by simpa using heap.trans union,
      Finmap.disjoint_empty _,dis,cap,?_,?_,?_,num,xs,spine,uniq,all_,records.trans first⟩
    · rw [zero];exact ok.blank big (empty j big)
    · have pos : 1≤loadSize j := Nat.le_add_left 1 _
      change _≤_+(2*K+20)*loadSize j
      rw [Nat.add_zero]
      exact (Nat.le_mul_of_pos_right _ pos).trans (Nat.le_add_left ..)
    · rw [points];exact stored.entries

end DCH.Primal.Physical.ChartIndex.Growth.Epoch
