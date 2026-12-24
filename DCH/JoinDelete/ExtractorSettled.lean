module

public import DCH.JoinDelete.ExtractorRefresh
import Mathlib.Tactic

/-! Both branches of CheckExtractor. On a rebuild the enclosing
forest receives the initialized and linked cache in the final heap. -/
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
open Online.Search (meter)
local notation "credit_" => (Handle.potential (Uniform.potential meter))
local notation "rate_" => (Uniform.rate meter+412)
local notation "engine_" => (Uniform.ops meter)
local notation "after_" => I.replace d p L
local notation "news_" => I.report (I.replace d p L)

variable {s : Cache} {v : Core} {raw : LocatorTable} {g : Point → ℕ}

open ForkPath.Borrowed ForkPath.Borrowed.Compact
open ExtractorMove (Local)
open Merger.Physical.BridgeCode (exclusive)
variable {dir l r : ℕ} {D : Physical.Directory} {A B : List Cell}
  {u t : Local} {start : Point → ℕ} {es : List Item} {h : Storage}


local notation "billed_" => (Uniform.rate meter+412+437)

namespace Refresh
open SharedHandle.Creation
theorem check {Q} {f live d send forest root limit pivot before}
    (opened : OpenCheck Q (Paid publicOps live f layout credit_ billed_) live d send publicOps (Fresh d)
      forest root limit pivot before)
    (m : Mem) (s : TraversalState Cache) (state : forest m.heap s) (size : m.size≤limit)
    (atRoot : m.reg 12=.ptr root) (slot : m.reg 2=.ptr pivot.addr) (detached : Detached d m.heap pivot.point pivot.addr)
    (counter : FingerTree.Code.read m.heap root 2=some (.scalar (UpperChain s.store).length))
    (packet : send=true → Packet d m.heap (newlyVisible before s.store) (m.reg 0))
    (fresh : ∃ h,forest h s ∧ Extends h m.heap ∧ (send=true → PacketCopy.FreshPacket d h m.heap (newlyVisible before s.store) (m.reg 0)))
    (valid : s.tree.Valid layout) (fit : (Form.branch true f .leaf).Fits false s.tree)
    (absent : pivot.point∉s.store)
    (meaning : ∀k b,forest k b → b.tree.Valid layout) :
    ∃ n z,(operation Q).Runs m n (ForkPath.clock z-ForkPath.clock s+20) limit ∧ ForkPath.clock s≤ForkPath.clock z ∧
      CheckRun publicOps (.branch true f .leaf) (Paid publicOps live f layout credit_ billed_) s z ∧
      Settled (.branch true f .leaf) layout credit_ billed_ live s z ∧ forest n.heap z ∧
      (send=true → Packet d n.heap (newlyVisible before s.store) (n.reg 0)) ∧ n.reg 2=.ptr pivot.addr ∧
      Detached d n.heap pivot.point pivot.addr ∧ n.reg 12=.ptr root := by
  obtain ⟨tree,time,units⟩ := s
  cases tree with
  | leaf => contradiction
  | fork l r cm tab =>
    cases r with
    | fork => obtain ⟨_,bad,_⟩ := fit;contradiction
    | leaf X =>
      let a : TraversalState Cache := ⟨l,time,units⟩
      obtain ⟨child,owner,counts,positive⟩ := opened m a X cm tab state size atRoot slot detached fresh
      by_cases need : needsExtraction a.store X.toFinset
      · obtain ⟨site,close⟩ := positive need
        obtain ⟨n,z,go,mon,check,new_,report,old,held,where_⟩ := run site cm tab f atRoot size
          (counts counter) valid.2.2.1 (fit.2.2 rfl).2.2.1 need absent
        have installed := close _ _ (forget_mount new_)
        exact ⟨n,z,go.mono (Nat.le_add_right ..) le_rfl,mon,check,
          proper_settled public_spec check valid fit (meaning _ _ installed),installed,report,old,held,where_⟩
      · have go := keep_runs (.seq 0 (prepare Q) ExtractorInstall.program) m atRoot (counts counter) need
        refine ⟨_,_,go.mono (by simp) size,le_rfl,.keep need,proper_settled public_spec (.keep need) valid fit valid,state,packet,?_,detached,?_⟩ <;>
          simpa [loaded,Store.put,Function.update] using (by first | exact slot | exact atRoot)


end Refresh

end Paper

end DCH.JoinDelete.Physical.ExtractorGate
