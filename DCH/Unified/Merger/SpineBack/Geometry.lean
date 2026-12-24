module
public import DCH.Unified.Merger.DisjointCore.Unspaced
public import DCH.Unified.Merger.SpineBack.Paths
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineBack
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore PerturbCmp Filter DisjointCoreWindow SpineCore SpineCore.Init
open TieBookWrapper (Heap Row Split Name Mem Micro Code)
open MergerBands
open scoped Classical

open Cross Axis Overlay Historical Seeding DisjointCoreFront Set

variable {x : Data} {base g h f k : Heap} {r : ℕ} {tab : IncidentTable}
  {τ : Params} {c : Columns} {I A : Inputs} {G : Finset Point} {u : Name} {d : Bool}

variable {z : SiteData} {o : OwnerRec}

theorem models_before (logic : BareLogical x I G u) :
    ∀ᶠ t in levels, Model t (painted t I G) I x (columns t (painted t I G) x) := by
  filter_upwards [logic.geometry,Seek.nested logic.legal G,
    History.from_bare logic false,History.from_bare logic true] with t g nest a b
  obtain ⟨pad,cert,_⟩ := g
  obtain ⟨_,_,n⟩ := nest
  exact ⟨cert,pad,⟨_,_,n⟩,Axis.shape cert pad n b.some,fun d => by cases d;exact b;exact a⟩

theorem models (logic : Logical x I G u) :
    ∀ᶠ t in levels, Model t (painted t I G) I x (columns t (painted t I G) x) := models_before logic.bare

/-- The incident-table lookup also works with prepared and retired tie flags. -/
theorem slot_iff {n : Name} (live : LiveGraph x r base g tab) (l : BareLogical x I G n)
    (mz : z ∈ spine x) (mo : o ∈ owners x) (high : Bool) :
    target tab high z = some o.addr ↔ sourceOf high z = some (o.src (!high)) := by
  obtain ⟨s,ms,own⟩ := List.mem_filterMap.mp (show o ∈ owners x from mo)
  have src := (owner_access live.graph ms own).2.2 (!high)
  unfold Cross.target
  cases e : sourceOf high z with
  | none => simp
  | some v =>
    simp only [Option.bind_some,Option.some.injEq]
    constructor
    · intro hit
      have m := source_mem live mz e
      have mem : o.addr ∈ (slot high (tab v)).toFinset := by simp [hit]
      rw [slots live high v m] at mem
      obtain ⟨q,mq,eq⟩ := Finset.mem_image.mp mem
      obtain ⟨a,b⟩ := Finset.mem_filter.mp mq
      have same := owner_injective_before live.graph l (List.mem_toFinset.mp a) mo eq
      exact b.symm.trans (congrArg (fun u => u.src (!high)) same)
    intro eq
    subst v
    have mem : o.addr ∈ (slot high (tab (o.src (!high)))).toFinset := by
      rw [slots live high _ src]
      exact Finset.mem_image.mpr ⟨o,Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr mo,rfl⟩,rfl⟩
    simpa [Option.mem_def] using mem

theorem ownerLinks {u : Name} (live : LiveGraph x r base g tab) (l : BareLogical x I G u)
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
    (fun z n => (slot_iff live l (eq.symm ▸ n) mo true).trans
      (left_match live m (eq.symm ▸ n) mo desc))
    (fun z n => (slot_iff live l (eq.symm ▸ n) mo false).trans
      (right_match live m (eq.symm ▸ n) mo desc))
  exact ⟨_,lk,p.trans vs.1,q.trans vs.2⟩


end DCH.Unified.Merger.SpineBack
