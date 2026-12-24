module
public import DCH.Unified.Merger.DisjointCoreCreate.CellDirection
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

open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (volume Name)
open Archive Bands SymbolicCreate
namespace Cell

def both : Bands.Code := .seq (pin 8) (direction false) (direction true)

structure Pair (s t : Bank) (x : Data) (I : Inputs) (l r : List SiteData) : Prop where
  rows : ∃ y, Attached I x false s.heap y l ∧ Attached I x true y.heap t r ∧ slot t 4 = slot y 4
  keep : ∀ i : Port, i.val < 9 → i ≠ 4 → i ≠ 5 → slot t i = slot s i

variable {s t : Bank} {I : Inputs} {f h : Heap} {x : Data} {d : Directory} {u : Name}

theorem both_runs (m : MarkedState d I f s x u h) :
    ∃ t l r, both.Runs s t ((rate+rate+1)*volume I) (s.size+912*volume I) ∧ Pair s t x I l r := by
  have cur (b) : slot s (lanePort b) = first (x.lane b) := by
    cases b
    · exact m.heads 0
    exact m.heads 1
  have nodes (b) : slot s (Bands.src b) = front ((x.lane b).map Loc.node) := by
    cases b
    · exact m.heads 2
    exact m.heads 3
  have sub : HeapSub h s.heap := fun _ _ => m.part.read
  obtain ⟨y,l,one,left,k⟩ :=
    direction_runs m.legal m.sources m.body sub (Origins.inputs m) nodes cur m.projection false
  have save : Keeps s y 4 := by
    intro i hi
    exact k i (by omega) (fun e => by subst i;contradiction)
  have ext := extend left.chain
  obtain ⟨t,r,two,right,p⟩ := direction_runs m.legal m.sources m.body (fun _ _ i => ext _ _ (sub _ _ i))
    (retain (Origins.inputs m) ext save le_rfl) (fun b => (save _ (by cases b <;> decide)).trans (nodes b))
    (fun b => (save _ (by cases b <;> decide)).trans
      (cur b)) m.projection true
  have sz := one.output_size
  have pos : 1 ≤ volume I := by unfold volume;omega
  refine ⟨t,l,r,(Routine.seq_runs _ one two).mono (by simp only [Nat.add_mul];omega)
    (by omega),⟨y,left,right,p 4 (by decide) (by decide)⟩,?_⟩
  intro i hi a b
  exact (p i hi b).trans (k i hi a)

theorem History.clean {b : Bool} {r : ℝ} {gs : List SymGap} {ss : List SiteData}
    (a : History I x b r f h gs ss) :
    ∀ s ∈ ss, s.polarity = b ∧ s.owner = none ∧ siteReserve s ≤ treeRate*(1+s.inner.length) := by
  induction a with
  | nil => simp
  | cons _ add ih =>
    intro z m
    rcases List.mem_cons.mp m with rfl|m
    · obtain ⟨_,_,_,_,_,i⟩ := add.install
      obtain ⟨_,layer,_⟩ := i.rows
      exact ⟨add.side,i.vacant,layer.tree.reserve⟩
    exact ih z m

theorem Attached.certified {b : Bool} {ss : List SiteData} (a : Attached I x b f t ss)
    {g : Heap} (m : MarkedState d I g s x u h) :
    ∀ᶠ p in levels, let J := painted p I ∅
      Certified p (J.side b) (J.side (!b)) (x.family p (!b)) ss := by
  obtain ⟨_,_,_,_,trace,_⟩ := a.trace
  let y := {x with archive := fun _ => ss}
  have eq : (y.archive b).filter (fun s => s.owner.isNone) = ss :=
    List.filter_eq_self.mpr (fun z n => by simp [(trace.clean z n).2.1])
  filter_upwards [seed_archive (x:=y) m.legal b (m.cuts _),m.projection,
    Anchors.faithful (x:=x) m.legal b (m.cuts _)] with p cert pr ok
  intro J
  have rows : Written p J I b y := by rw [Written,eq];exact trace.written pr _ ok
  have result := cert rows
  rw [eq] at result
  exact result

end Cell
end DCH.Unified.Merger.DisjointCoreCreate
