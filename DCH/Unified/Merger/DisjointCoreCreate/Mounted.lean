module
public import DCH.Unified.Merger.DisjointCoreCreate.BridgeBank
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
open TieBookWrapper (Name values)
open DisjointCore.Report (Path fromSpine)

structure Mounted (d : Directory) (I : Inputs) (x : Data) (u : Name) (root : ℕ) (h : Heap) : Prop where
  graph : Graph x root h
  bases : Bases d I x h
  names : ∀ p ∈ I.visible, ∃ v ∈ x.lane (Tie.leader I ∅ p),
    v.point = real ∅ (Tie.leader I ∅ p) p ∧ v.addr = u p
  order : PublicOrder x.hull I u

namespace Mounted
variable {d : Directory} {I : Inputs} {x : Data} {u : Name} {root : ℕ} {h : Heap}
variable (rep : Mounted d I x u root h)
include rep

theorem locator_base : ∀ p ∈ I.visible, ∃ row, h.lookup (u p) = some row ∧
    row 0 = .ptr (d.base p) ∧ row 4 = TieBookWrapper.bit (Tie.leader I ∅ p) := by
  have g := rep.graph
  have dir := rep.bases
  intro p mp
  obtain ⟨v,m,hp,addr⟩ := rep.names p mp
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp m
  obtain ⟨side,empty,_,a,b,_,lk⟩ := (g.lanes _).cells i hi
  have nonempty : (x.lane (Tie.leader I ∅ p))[i].base ≠ none := by
    rw [Ne,empty,Loc.virtual,hp,real]
    split_ifs <;> simp
  obtain ⟨j,hj⟩ := Option.ne_none_iff_exists'.mp nonempty
  have base := (dir.realBase _ (inAll m) j hj).2
  rw [hp] at base
  refine ⟨_,addr ▸ lk,?_,?_⟩
  · change optPtr _ = _
    rw [hj,base]
    rfl
  exact congrArg TieBookWrapper.bit side

theorem start :
    ∃ r a b c x y z, h.lookup root = some r ∧ r 8 = .ptr a ∧ h.lookup a = some x ∧
      x 9 = .ptr b ∧ h.lookup b = some y ∧ y 9 = .ptr c ∧ h.lookup c = some z ∧
      Path (values d I ∅ u) h (z 9) I.visible := by
  have g := rep.graph
  obtain ⟨a,b,c,j,e,f,nil,m,order⟩ := rep.order
  unfold ids at order
  obtain ⟨r,lk,base,_⟩ := g.hullRow m
  rw [nil] at base
  have path := g.hullSpine
  rw [order] at path
  obtain ⟨_,ra,la,ab,rb,lb,bc,rc,lc,tail⟩ := path
  refine ⟨_,a.addr,b.addr,c.addr,_,_,_,g.header,?_,la,ab,lb,bc,lc,
    fromSpine (d:=j.addr) (e:=e.addr) (f:=f.addr) tail ⟨_,lk,base⟩ rep.locator_base⟩
  change front (x.hull.map Loc.addr) = _
  rw [order]
  rfl

end Mounted

end DCH.Unified.Merger.DisjointCoreCreate
