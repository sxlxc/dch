module

public import DCH.JoinDelete.ExtractorInstalled
public import DCH.Merger.Machine.ReplaceSymbolicEnd
import Mathlib.Tactic

/-! Both outcomes of the paper's density check, including a physical
Create on violation. The remaining local premises describe the forest
and the paid recursive deletion on the smaller child. -/
@[expose] public section
noncomputable section
namespace DCH.JoinDelete.Physical.ExtractorGate
open PointerMachine FingerTree.Code Merger Merger.Physical SourceSplice ForkPath
open SharedHandle.Alignment (Item locate addresses)
open ExtractorMove (Mem)
open scoped Classical

variable {σ : Type} {op : Operations σ} {rep : σ → Inputs → LocatorTable → Prop}
  {φ : σ → ℕ} {C : ℕ} {I J : Inputs} {loc : LocatorTable} {p : Point} {d : Bool} {L : List Point}

namespace Paper
open Merger.Physical.PaperReplace.Direct.Symbolic
open Online (scale)
open Online.Search (meter)

abbrev Core := Merger.Physical.PaperReplace.Direct.Symbolic.State scale
abbrev Cache := Handle.State Core
abbrev impl := Handle.ops (Uniform.ops meter)
abbrev layout := Handle.Rep (Uniform.ops meter) PaperReplace.Direct.Symbolic.Rep
abbrev stored := Resident (Uniform.ops meter) PaperReplace.Direct.Symbolic.Rep
local notation "credit_" => (Handle.potential (Uniform.potential meter))
local notation "rate_" => (Uniform.rate meter+412)

theorem verified : Spec impl layout credit_ rate_ := Handle.specification Online.Search.specification


theorem check {Q} {f live d send forest root limit pivot before}
    (opened : OpenCheck Q (Paid impl live f layout credit_ rate_) live d send impl stored
      forest root limit pivot before)
    (m : Mem) (s : TraversalState Cache) (state : forest m.heap s) (size : m.size≤limit)
    (atRoot : m.reg 12=.ptr root) (slot : m.reg 2=.ptr pivot.addr) (detached : Detached d m.heap pivot.point pivot.addr)
    (counter : FingerTree.Code.read m.heap root 2=some (.scalar (UpperChain s.store).length))
    (packet : send=true → Packet d m.heap (newlyVisible before s.store) (m.reg 0))
    (fresh : ∃ h,forest h s ∧ Extends h m.heap ∧ (send=true → PacketCopy.FreshPacket d h m.heap (newlyVisible before s.store) (m.reg 0)))
    (valid : s.tree.Valid layout) (fit : (Form.branch true f .leaf).Fits false s.tree)
    (absent : pivot.point∉s.store)
    (meaning : ∀k b,forest k b → b.tree.Valid layout) :
    ∃ n z,(gate (active Q)).Runs m n (clock z-clock s+20) limit ∧ clock s≤clock z ∧
      CheckRun impl (.branch true f .leaf) (Paid impl live f layout credit_ rate_) s z ∧
      Settled (.branch true f .leaf) layout credit_ rate_ live s z ∧ forest n.heap z ∧
      (send=true → Packet d n.heap (newlyVisible before s.store) (n.reg 0)) ∧ n.reg 2=.ptr pivot.addr ∧
      Detached d n.heap pivot.point pivot.addr ∧ n.reg 12=.ptr root := by
  obtain ⟨n,z,run,mon,trace,post,rest⟩ := gate_installed Online.Search.specification opened m s
    state size atRoot slot detached counter packet fresh valid fit absent
  exact ⟨n,z,run,mon,trace,proper_settled verified trace valid fit (meaning _ _ post),post,rest⟩

end Paper

end DCH.JoinDelete.Physical.ExtractorGate
