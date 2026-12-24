module
public import DCH.Unified.Merger.SpineCore.CrossPick
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineCore.Init
open PointerMachine DCH.Merger DCH.Unified.JoinDelete HeapFrame
open DisjointCore PerturbCmp Filter DisjointCoreWindow
open TieBookWrapper (Heap Row Split Name volume Mem Micro Code)
open FingerTree24Mut (Step)
open scoped Classical

namespace Cross
open Overlay Historical Seeding Axis DisjointCoreFront
open Set
variable {S T : Finset Point} {G K : Finset Shortcut} {τ : Params} {A I : Inputs}
  {x : Data} {g base h f : Heap} {r : ℕ} {tab : IncidentTable}
  {d : Bool} {c : Columns} {z : SiteData} {o : OwnerRec}

def Written (x : Data) (tab : IncidentTable) (h : Heap) :=
  ∀ o ∈ owners x, ∃ row, h.lookup o.addr = some row ∧
    row 6 = pick tab true o.addr .nil (spine x) ∧ row 7 = pick tab false o.addr .nil (spine x)

theorem owner_links {u : Name} (live : LiveGraph x r base g tab) (l : Logical x I ∅ u)
    (m : Model τ A I x c) (done_ : Written x tab h) : OwnerLinks τ A x h c := by
  intro s ms o own
  have mo : o ∈ owners x := List.mem_filterMap.mpr ⟨_,ms,own⟩
  obtain ⟨w,desc⟩ := m.describe mo
  obtain ⟨_,_,pre,post,eq,left,right⟩ := m.place w
  have a := w.e.front
  have b := w.i.front
  rw [w.same] at b
  have meet : w.e.point ∈ upperHull A.left.toFinset ∧ w.e.point ∈ upperHull A.right.toFinset := by
    have aux (d) (p : Point) (s : p ∈ upperHull (Stu A d)) (t : p ∈ upperHull (Stu A (!d))) :
        p ∈ upperHull A.left.toFinset ∧ p ∈ upperHull A.right.toFinset := by
      cases d
      · exact ⟨s,t⟩
      exact ⟨t,s⟩
    exact aux _ _ a b
  refine ⟨_,meet.1,meet.2,desc.between,pre,post,eq,?_,?_,?_⟩
  · intro z n
    have col := last_eq left _ n
    have mz : z ∈ spine x := eq.symm ▸ List.mem_append_left _ (List.mem_of_getLast? n)
    have pol := m.before (w:=w) mz col
    refine ⟨m.plain mz pol,?_,col⟩
    have same := col.trans (congrArg Prod.fst w.same.symm)
    have opposite {d : Bool} (v : Joint A d) (p : z.polarity = !d)
        (e : c.hi z = v.i.point.1) : z.hi.kind = .equality := by
      cases d <;> exact m.equal (high:=true) mz p v.i e
    exact opposite w pol same
  · intro z n
    have col := first_eq right _ n
    have mz : z ∈ spine x := eq.symm ▸ List.mem_append_right _ (List.mem_of_mem_head? n)
    have pol := m.after (w:=w) mz col
    exact ⟨m.plain mz pol,m.equal (high:=false) mz pol w.e col,col⟩
  obtain ⟨row,lk,p,q⟩ := done_ o mo
  rw [eq] at p q
  have vs := picks (tab:=tab) (i:=o.addr) left right
    (fun z n => (target_iff live l (eq.symm ▸ n) mo true).trans
      (left_match live m (eq.symm ▸ n) mo desc))
    (fun z n => (target_iff live l (eq.symm ▸ n) mo false).trans
      (right_match live m (eq.symm ▸ n) mo desc))
  exact ⟨_,lk,p.trans vs.1,q.trans vs.2⟩

end Cross

end DCH.Unified.Merger.SpineCore.Init
