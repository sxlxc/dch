module

public import DCH.JoinDelete.ExtractorFramed
import Mathlib.Tactic

/-! CheckExtractor on the shared heap with the native Create call. -/
@[expose] public section
noncomputable section
namespace DCH.JoinDelete.Physical.ExtractorGate
open PointerMachine FingerTree.Code Merger Merger.Physical SourceSplice ForkPath
open SharedHandle.Alignment (Item locate addresses)
open ExtractorMove (Mem)
open scoped Classical

variable {σ : Type} {op : Operations σ} {rep : σ → Inputs → LocatorTable → Prop}
  {φ : σ → ℕ} {C : ℕ} {I J : Inputs} {loc : LocatorTable} {p : Point} {d : Bool} {L : List Point}

theorem gate_installed {Q} {step : PhysicalStep (Handle.State σ)} {f live d send forest root limit pivot before}
    (spec : Spec op rep φ C) (opened : OpenCheck Q step live d send (Handle.ops op) (Resident op rep)
      forest root limit pivot before)
    (m : Mem) (s : TraversalState (Handle.State σ)) (state : forest m.heap s) (size : m.size≤limit)
    (atRoot : m.reg 12=.ptr root) (slot : m.reg 2=.ptr pivot.addr) (detached : Detached d m.heap pivot.point pivot.addr)
    (counter : FingerTree.Code.read m.heap root 2=some (.scalar (UpperChain s.store).length))
    (packet : send=true → Packet d m.heap (newlyVisible before s.store) (m.reg 0))
    (fresh : ∃ h,forest h s ∧ Extends h m.heap ∧ (send=true → PacketCopy.FreshPacket d h m.heap (newlyVisible before s.store) (m.reg 0)))
    (valid : s.tree.Valid (Handle.Rep op rep)) (fit : (Form.branch true f .leaf).Fits false s.tree)
    (absent : pivot.point∉s.store) :
    ∃ n z,(gate (active Q)).Runs m n (clock z-clock s+20) limit ∧ clock s≤clock z ∧
      CheckRun (Handle.ops op) (.branch true f .leaf) step s z ∧ forest n.heap z ∧
      (send=true → Packet d n.heap (newlyVisible before s.store) (n.reg 0)) ∧ n.reg 2=.ptr pivot.addr ∧
      Detached d n.heap pivot.point pivot.addr ∧ n.reg 12=.ptr root := by
  have site : OpenCheck Q step live d send (withFrame (Handle.ops op)) (Resident op rep)
      forest root limit pivot before := by
    intro mem a X cache tab base ps current cap head_ ptr_ gone held
    obtain ⟨left,right,counts,build⟩ := opened mem a X cache tab current cap head_ ptr_ gone held
    refine ⟨left,right,counts,fun need => ?_⟩
    obtain ⟨plan,close⟩ := build need
    exact ⟨plan,fun h z rebuilt => close h z ⟨rebuilt.layout⟩⟩
  obtain ⟨n,z,run,mon,check,rest⟩ := gate_at_site (native_create spec) site m s state size atRoot
    slot detached counter packet fresh valid fit absent
  exact ⟨n,z,run,mon,local_run check,rest⟩

end DCH.JoinDelete.Physical.ExtractorGate
