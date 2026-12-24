module

public import DCH.Hull.ChartSlotFork
public import DCH.Hull.ChartSlotWireMappedMounted
import Mathlib.Tactic

/-! Publish a packed join with both reusable merger caches. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
open PointerMachine HeapFrame JoinDelete.Physical Kinetic
open Merger.Physical (Extends)
open scoped Classical

variable {σ : Type} {ops : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {d : JoinDelete.Physical.Directory} {a b : BlockState.Store rep} {w v : Word}
  {m frame : Rows 6} {H : Rows 9} {mate : ℕ → ℕ}


theorem fork_resident (hs : Merger.Spec ops rep φ C) (s : Host 16)
    (heap : s.heap=m ∪ frame) (away : m.Disjoint frame) (release : Release m (s.reg head))
    (packed_ : Packed H m mate) (closed : Closed H)
    (left : Present a) (right : Present b) (dis : Disjoint a.lines b.lines)
    (q : Root d H a.lines w) (u : Root d H b.lines v)
    (lhs : s.reg (reg 12)=w) (rhs : s.reg (reg 15)=v) :
    let z := (BlockState.primary hs).join a b
    ∃t k K next,fork.Runs s t (948*z.time) (s.size+6*z.time) ∧
      t.heap=k ∪ frame ∧ k.Disjoint frame ∧ Release k (t.reg head) ∧
      m.keys⊆k.keys ∧ Kept H m mate K k next ∧ Packed K k next ∧ Closed K ∧ Extends H K ∧
      Present z.ret ∧ Nonempty (Root d K z.ret.lines (t.reg (reg 13))) ∧
      ∃child leaf root,
        Nonempty (Wire.Mounted H K d a.lines b.lines q.cells u.cells q.node u.node child leaf root) ∧
        t.reg (reg 13)=.ptr root ∧ t.reg (reg 12)=.ptr child ∧ t.reg (reg 15)=.ptr leaf := by
  obtain ⟨t,k,K,next,run,union,sep,rel,sub,kept,pk,cl,ext,live,out,J,g,c,e,r,emb,fixed,⟨wired⟩,v₁,v₂,v₃⟩ :=
    fork_detail hs s heap away release packed_ closed left right dis q u lhs rhs
  exact ⟨t,k,K,next,run,union,sep,rel,sub,kept,pk,cl,ext,live,out,g c,g e,g r,
    Wire.two_packed q u wired emb closed fixed,v₁,v₂,v₃⟩

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
