module

public import DCH.Unified.Merger.DirectLinks.Splice
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DirectLinks
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine PerturbCmp PhysMergerImpl
open FingerTree24Mut (Step)
open scoped Classical

variable {d : Directory} {dir phi : ℕ} {I J : Inputs} {loc : LocatorTable}
    {side : Bool} {p : Point} {L : List Point} {s : State}
    {h f : Rows 10} {packet : Word}

def Located (d : Directory) (I J : Inputs) (loc : LocatorTable) (h : Rows 10) :=
  ∃ loc' : LocatorTable, loc'.Valid J ∧
    (∀ q ∈ I.visible, q ∈ J.visible → loc'.locate q = loc.locate q) ∧
    ∀ q ∈ J.visible, ∃ r, h.lookup (loc'.locate q) = some r ∧ r 0 = .ptr (d.base q)

theorem makeTable (inj : Set.InjOn d.base (↑J.points : Set Point))
    (old : Stable d I J loc h) (new : ∀ q ∈ J.visible, ∃ i r,
      h.lookup i = some r ∧ r 0 = .ptr (d.base q)) : Located d I J loc h := by
  let addr := fun q => if q ∈ I.visible then loc.locate q
    else if m : q ∈ J.visible then (new q m).choose else 0
  have base (q) (m : q ∈ J.visible) :
      ∃ r, h.lookup (addr q) = some r ∧ r 0 = .ptr (d.base q) := by
    by_cases e : q ∈ I.visible
    · rw [show addr q = loc.locate q by simp [addr,e]]
      exact old q e m
    rw [show addr q = (new q m).choose by simp [addr,e,m]]
    exact (new q m).choose_spec
  let read := fun i => if x : ∃ q ∈ J.visible, addr q = i then some x.choose else none
  refine ⟨⟨addr,read⟩,?_,fun q m _ => by change addr q = _;simp only [addr,ite_eq_left m],base⟩
  intro q m
  have ex : ∃ x ∈ J.visible, addr x = addr q := ⟨q,m,rfl⟩
  change read (addr q) = some q
  rw [show read (addr q) = some ex.choose by simp only [read,dite_eq_left ex]]
  obtain ⟨n,e⟩ := ex.choose_spec
  obtain ⟨r,l,b⟩ := base _ n
  obtain ⟨v,k,c⟩ := base _ m
  rw [e,k] at l
  obtain rfl := Option.some.inj l
  exact congrArg some (inj (Tie.visible_point n) (Tie.visible_point m) (Word.ptr.inj (b.symm.trans c)))

theorem SpliceResult.located (post : SpliceResult d dir I loc phi side p L h f packet s)
    (legal : I.Legal) (edit : LegalReplace I side p L)
    (stored : DirStored10 d f (I.points ∪ L.toFinset)) :
    Located d I (I.replace side p L) loc s.heap := by
  rcases post with ⟨_,_,heap,rep,_⟩|⟨gone,_,u,g,live,cs,ls,bs,rs,_,a,_,r,heap,_,_,stable⟩
  · refine ⟨loc,rep.valid_loc,fun _ _ _ => rfl,?_⟩
    intro q m
    obtain ⟨v,l,b⟩ := rep.locator_base _ m
    exact ⟨v,by rw [heap,Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some l),l],b⟩
  apply makeTable (stored.2.mono (fun _ m => pool edit legal gone m))
  · intro q m n
    obtain ⟨v,l,b⟩ := stable q m n
    exact ⟨v,by rw [heap,Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some l),l],b⟩
  intro q m
  obtain ⟨i,v,l,b⟩ := a.covered _ m
  obtain ⟨w,k,e⟩ := r.2.1.low _ _ (a.heap _ _ l)
  exact ⟨i,w,k,(e 0 (by decide)).trans b⟩

theorem LocalEdit.window (post : LocalEdit d dir I loc side p L h f packet s) :
    ∃ xs bs ys k root, ∃ a : Site, Bypass.Paired k (MergerInit.source (I.replace side p L) side)
        (xs ++ bs ++ ys) ∧ Seed.Contains k s.heap ∧ bs.length = L.length ∧
      s.reg 0 = packet ∧ s.reg 2 = Search.front bs ∧ s.reg 3 = Back.last .nil bs ∧
      s.reg 4 = fieldAt h (loc.locate p) 8 ∧ s.reg 5 = fieldAt h (loc.locate p) 9 ∧
      s.reg 6 = .ptr a.leaf ∧ s.reg 7 = fieldAt h a.addr 7 ∧
      s.reg 10 = Search.back xs ∧ s.reg 11 = Search.front ys ∧
      s.reg 13 = (if p ∈ I.side (!side) then .scalar 1 else .nil) ∧
      s.reg 21 = fieldAt h a.addr 3 ∧ s.reg 22 = fieldAt h a.addr 1 ∧
      a.point = p ∧ fieldAt h a.addr 5 = .ptr a.node ∧ fieldAt h a.addr 6 = .ptr a.leaf ∧
      (∃ u, Window h (loc.locate p) root packet a xs ys u) := by
  obtain ⟨u,_,_,_,ls,bs,rs,_,a,⟨root,z,pt,node,leaf,w⟩,⟨o,e,_⟩,_⟩ := post
  obtain ⟨k,eq,sep,_,_,pair⟩ := a.track
  have len := congrArg List.length a.pts
  rw [List.length_map] at len
  refine ⟨ls,bs,rs,k,root,z,pair,?_,a.len.trans len,o.packet.trans w.packetHead,o.patchHead,
    o.patchTail,o.hullPrev.trans w.hullPrev,o.hullNext.trans w.hullNext,
    o.splitterLeaf.trans w.splitterLeaf,o.ownerShortcut.trans w.ownerShortcut,
    o.bypassPrev.trans w.bypassPrev,o.bypassNext.trans w.bypassNext,by
      rw [o.wasShared];split <;> simp_all only,
    o.prevNode.trans w.prevNode,o.nextNode.trans w.nextNode,pt,node,leaf,u,w⟩
  intro i r l
  have m := Finmap.mem_of_lookup_eq_some l
  rw [e.out _ (fun n => sep _ (Finmap.mem_keys.mp n) (Finmap.mem_union.mpr (.inl m))),eq]
  exact under sep ((Finmap.lookup_union_left m).trans l)

end DCH.Unified.Merger.DirectLinks
