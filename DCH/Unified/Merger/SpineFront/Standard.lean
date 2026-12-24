module
public import DCH.Unified.Merger.SpineFront.View
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineCore
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow PerturbCmp Filter SpineCore
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open scoped Classical

open ArchivePath (State)
open Extract Overlay Historical SpineCore.Init
open SpineCore.Init.Cross (Model)
variable {D : Directory} {root k : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name}
  {h f : Heap} {b flip : Bool} {p : Point} {xs : List Point} {s : State}



variable {x y : Data} {base g : Heap} {tab : IncidentTable} {d : Bool}
  {v : Loc} {pre tail : List Loc}

def Complete (root : ℕ) (h : Heap) :=
  ∃ y base g tab, LiveGraph y root base g tab ∧ SpineOverlay y g h ∧ h.lookup root = some (headerRow y)

theorem Complete.of_rep (rep : SpineCoreRep D root I K u k h) : Complete root h := by
  obtain ⟨_,_,_,_,live,_,_,_,ov,hdr⟩ := rep.layout
  exact ⟨_,_,_,_,live,ov,hdr⟩

theorem Complete.of_physical
    (lay : ∃ base g tab, LiveGraph x root base g tab ∧ SpineOverlay x g h)
    (hdr : h.lookup root = some (headerRow x)) : Complete root h := by
  obtain ⟨_,_,_,a,ov⟩ := lay
  exact ⟨_,_,_,_,a,ov,hdr⟩

theorem view_link (live : ViewGraph x root base g tab) (ov : SpineOverlay x g h)
    (span : x.lane d = pre ++ v::tail) :
    ∃ row, h.lookup v.addr = some row ∧ row 1 = front (tail.map Loc.addr) ∧
      (scalarTag g v.addr → scalarTag h v.addr) := by
  have lt : pre.length < (x.lane d).length := by simp [span]
  have eq : (x.lane d)[pre.length] = v := by simp [span]
  obtain ⟨_,_,_,_,_,_,lk⟩ := (live.graph.lanes d).cells _ lt
  rw [eq] at lk
  have m : v ∈ x.all := inAll (b:=d) (by simp [span])
  refine ⟨_,view_read live ov m (live.placed.loc v (List.mem_toFinset.mpr m) _ lk),?_,?_⟩
  · change next ((x.lane d).map Loc.addr) pre.length = _
    rw [next,span,List.map_append,List.getElem?_append_right (by simp)]
    simp [front,List.head?_eq_getElem?]
  rintro ⟨_,rd,tag⟩
  exact ⟨_,view_read live ov m rd,tag⟩

theorem Complete.live (a : Complete root h) (live : ViewGraph x root base g tab)
    (ov : SpineOverlay x g h) (hdr : h.lookup root = some (headerRow x)) :
    LiveGraph x root base g tab := by
  obtain ⟨y,_,_,_,src,lay,top⟩ := a
  apply live.live
  intro v mv
  obtain ⟨d,m⟩ : ∃ d, v ∈ x.lane d :=
    (List.mem_append.mp mv).elim (fun t => ⟨false,t⟩) (fun t => ⟨true,t⟩)
  have e := Option.some.inj (hdr.symm.trans top)
  have start : front ((x.lane d).map Loc.addr) = front ((y.lane d).map Loc.addr) := by
    cases d
    · exact congrFun e 0
    exact congrFun e 1
  suffices go : ∀ pre xs prior ys, x.lane d = pre ++ xs → y.lane d = prior ++ ys →
      front (xs.map Loc.addr) = front (ys.map Loc.addr) → v ∈ xs → ¬scalarTag g v.addr from
    go [] _ [] _ (by simp) (by simp) start m
  intro pre xs
  induction xs generalizing pre with
  | nil => simp
  | cons u xs ih =>
    intro prior ys l r head mem
    cases ys with
    | nil => contradiction
    | cons w ys =>
      have eq : u.addr = w.addr := Word.ptr.inj head
      obtain ⟨row,rd,step,vis⟩ := view_link live ov l
      obtain ⟨_,lk,more,_⟩ := view_link src.view lay r
      rcases List.mem_cons.mp mem with rfl | hit
      · intro tag
        have bad := vis tag
        rw [eq] at bad
        exact plain_tag src lay (inAll (b:=d) (by simp [r])) bad
      rw [eq] at rd
      rw [Option.some.inj (rd.symm.trans lk)] at step
      exact ih (pre++[u]) (prior++[w]) ys (by simp [l]) (by simp [r])
        (step.symm.trans more) hit

theorem hot_read (live : ViewGraph x root base g tab) (ov : SpineOverlay x g h)
    (m : v ∈ x.all) (plain : ¬scalarTag h v.addr)
    {row : Row} (lk : base.lookup v.addr = some row) :
    h.lookup v.addr = some (DisjointCore.pinned row (tab v)) := by
  have off : ¬scalarTag g v.addr := by
    rintro ⟨_,rd,tag⟩
    exact plain ⟨_,view_read live ov m rd,tag⟩
  rw [←plainViewRow off]
  exact view_read live ov m (live.placed.loc _ (List.mem_toFinset.mpr m) _ lk)

end DCH.Unified.Merger.SpineCore
