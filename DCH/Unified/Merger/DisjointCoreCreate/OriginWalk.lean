module
public import DCH.Unified.Merger.DisjointCoreCreate.OriginBank
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreCreate
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore InitLane PerturbCmp CertRefine.PerturbBridge
open TieBookWrapper (Mem Heap Row Micro)
open MergerInit.Machine
open FingerTree24Mut (Step)
open scoped Classical

open MergerBands.Gaps SymbolicCreate Bands
namespace Origins
variable {B : MergerInit.Retain.Book} {x : Data}

def walk (visit : Bands.Code) := repeatWhileNeq (work 2) (work 8) (pin 8)
  (.seq (pin 8) nextCell visit)

def forCells (visit : Bands.Code) := Routine.seq (pin 8) setup (walk visit)

structure Visitor (B : MergerInit.Retain.Book) (base : Heap) (visit : Bands.Code) (peak : ℕ)
    (inv : List SymGap → Bank → ℕ → Prop) : Prop where
  size : ∀ {gs s c}, inv gs s c → s.size ≤ peak
  sub : ∀ {gs s c}, inv gs s c → HeapSub base s.heap
  run : ∀ {gs g s t c}, inv (gs++[g]) s c → same s t → At B base (scratch t) gs →
    MergerInit.Retain.Col B t.heap (t.reg (work 4)) g.lo → MergerInit.Retain.Col B t.heap (t.reg (work 5)) g.hi →
    ∃ u k r, visit.Runs t u k peak ∧ inv gs u r ∧ At B base (scratch u) gs ∧ k+r ≤ c

variable {visit : Bands.Code} {peak c : ℕ} {inv : List SymGap → Bank → ℕ → Prop}
  {s : Bank} {I : Inputs} {b : Bool} {f : Heap}

theorem walk_runs {base : Heap} (v : Visitor B base visit peak inv) (gs : List SymGap)
    (a : inv gs s c) (p : At B base (scratch s) gs) :
    ∃ t r, (walk visit).Runs s t (16*gs.length+1+c) peak ∧ inv [] t r := by
  have test : s.reg (work 2) = s.reg (work 8) ↔ gs = [] := by
    change (scratch s).reg 2 = (scratch s).reg 8 ↔ _
    rw [p.1,p.2.end_]
  induction gs using List.reverseRecOn generalizing s c with
  | nil => exact ⟨s,c,(whileNeq_done (test.mpr rfl)).mono (by omega) (v.size a),a⟩
  | append_singleton gs g ih =>
    have ne := mt test.mp (by simp)
    obtain ⟨t,go,save,rest,l,h⟩ := nextCell_runs (v.sub a) p
    obtain ⟨u,k,r,run,post,pos,le⟩ := v.run a save rest l h
    obtain ⟨z,d,back,fin⟩ := ih post pos (by
      change (scratch u).reg 2 = (scratch u).reg 8 ↔ _
      rw [pos.1,pos.2.end_])
    refine ⟨_,_,(whileNeq_step ne (Routine.seq_runs (pin 8) go run) back).mono ?_
      (max_le (max_le (v.size a) (max_le (v.size a) le_rfl)) (max_le (v.size post) le_rfl)),fin⟩
    rw [List.length_append,List.length_singleton];omega

theorem forCells_runs (v : Visitor (book I x b) s.heap visit peak inv) (out : Staged x I b f s)
    (init : ∀ t, same s t → inv (Archive.cells I b) t c) :
    ∃ t r, (forCells visit).Runs s t (16*(Archive.cells I b).length+14+c) peak ∧ inv [] t r := by
  obtain ⟨u,go,save,post⟩ := setup_runs out
  obtain ⟨t,r,back,fin⟩ := walk_runs v _ (init u save) post
  exact ⟨t,r,(Routine.seq_runs _ go back).mono (by omega)
    (max_le (save.size.symm.le.trans (v.size (init _ save))) le_rfl),fin⟩

end Origins
end DCH.Unified.Merger.DisjointCoreCreate
