module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.HeaderLayout
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase.HeaderFrame
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap Row Split)
open Filter PerturbCmp
open scoped Classical

variable {s : State} {z : SiteData} {p q l r w a b : Word} {xs : List SiteData}
    {d : WindowData} {J I G old K side pivot L flip extra}

private theorem map_pairs {α β : Type} {R S : α → β → Prop} {us vs}
    (pairs : List.Forall₂ R us vs) (imp : ∀ u v, v ∈ vs → R u v → S u v) :
    List.Forall₂ S us vs := by
  induction pairs with
  | nil => exact .nil
  | cons h _ ih => exact .cons (imp _ _ List.mem_cons_self h) (ih fun u v m => imp u v (.tail _ m))

private theorem change_rows (input : TwoPhaseInput s d J G old (z::xs) I K side pivot L flip extra)
    (hd : s.heap.lookup z.addr = some (siteRow z p q l r w)) :
    let t := put s z p q a b w
    DisjointCoreWindow.ArchivePath.Chains t.heap (fun side => (d.exteriorSites side).map SiteData.addr) ∧
    Worklist t.heap (z::xs) := by
  intro t
  have nd := input.distinct
  have keep (i) (ne : i ≠ z.addr) : t.heap.lookup i = s.heap.lookup i :=
    Finmap.lookup_insert_of_ne _ ne
  have move (i row) (lk : s.heap.lookup i = some row) (j : Fin 10) (small : j.val ≤ 1) :
      ∃ u, t.heap.lookup i = some u ∧ u j = row j := by
    by_cases e : i = z.addr
    · subst i
      obtain rfl := Option.some.inj (lk.symm.trans hd)
      refine ⟨siteRow z p q a b w,Finmap.lookup_insert _,?_⟩
      exact early j (by omega)
    exact ⟨_,(keep _ e).trans lk,rfl⟩
  constructor
  · refine ⟨fun c => ⟨(input.exterior.path c).1.move ?_,(input.exterior.path c).2.move ?_⟩,
      input.exterior.unique⟩
    all_goals exact fun i _ row lk => move i row lk _ (by decide)
  obtain ⟨⟨_,_,_,_,i,j,row,lo,hi⟩,tail⟩ := input.rows
  have e : w = front (xs.map SiteData.addr) := congrFun (Option.some.inj (hd.symm.trans row)) 9
  have sep := (input.sites z List.mem_cons_self).separate
  refine ⟨⟨p,q,a,b,i,j,?_,(keep _ sep.1.symm).trans lo,(keep _ sep.2.1.symm).trans hi⟩,
    worklist tail (fun _ m _ lk => (keep _ (tail_off nd _ m)).trans lk)⟩
  rw [← e];exact Finmap.lookup_insert _

/-- Only the two header fields used by non-inverted ends are constrained
by the current opening contract. The stop on an inverted end stays intact. -/
theorem change_header (input : TwoPhaseInput s d J G old (z::xs) I K side pivot L flip extra)
    (hd : s.heap.lookup z.addr = some (siteRow z p q l r w))
    (left : z.lo.kind ≠ .inverted → a = l) (right : z.hi.kind ≠ .inverted → b = r) :
    TwoPhaseInput (put s z p q a b w) d J G old (z::xs) I K side pivot L flip extra := by
  let t := put s z p q a b w
  have nd := input.distinct
  have keep (i) (ne : i ≠ z.addr) : t.heap.lookup i = s.heap.lookup i :=
    Finmap.lookup_insert_of_ne _ ne
  have same (y) (m : y ∈ z::xs) (back : Bool) :
      field t.heap (boundary y back).addr 3 = field s.heap (boundary y back).addr 3 := by
    rw [field,field,keep _ (payload_off nd y m _ (by cases back <;> simp [DisjointCoreFront.boundary]))]
  have agree (y) (m : y ∈ z::xs) (back : Bool) (ok : (boundary y back).kind ≠ .inverted) :
      field t.heap y.addr (outer back) = field s.heap y.addr (outer back) := by
    rcases List.mem_cons.mp m with rfl|m
    · rw [field,field,hd,show t.heap.lookup y.addr = _ from
        (show t.heap.lookup y.addr = some (siteRow y p q a b w) from Finmap.lookup_insert _)]
      cases back
      · exact left ok
      exact right ok
    rw [field,field,keep _ (tail_off nd _ (List.mem_flatMap.mpr ⟨y,m,by simp [Phase.ids_eq]⟩))]
  obtain ⟨x,root,caller,lane,part,geo⟩ := input.geometry
  have part' : WindowPartition t d x root caller (z::xs) := layout part
  obtain ⟨_,_,sp,dir,_,_,lanes,_⟩ := part'.layout
  obtain ⟨fence,regs,phy,sub,off,rows⟩ := input.search
  have key : z.addr ∈ (z::xs).flatMap SiteData.ids := by simp [Phase.ids_eq]
  refine { input with
    exterior := (change_rows (a:=a) (b:=b) input hd).1
    tape := fun i _ lk => (keep i (fun e => input.tape_off _ key
      (e ▸ Finmap.mem_of_lookup_eq_some lk))).trans (input.tape _ _ lk)
    rows := (change_rows (a:=a) (b:=b) input hd).2
    sites := ?_
    live := ⟨x,lane,fun c => (lanes c).mono (fun _ _ lk => sp.read ((swapSplit dir).read lk)),?_⟩
    walk := fun y m c act hit => by
      unfold Walk.target at hit ⊢
      rw [same y m c] at hit ⊢
      exact input.walk _ m c act hit
    search := ⟨fence,⟨regs.ul,regs.uh,regs.vl,regs.vh,regs.left,regs.right⟩,phy,fun i _ lk => (keep i (fun e =>
      off _ (Finmap.mem_of_lookup_eq_some lk) (e.symm ▸ key))).trans (sub _ _ lk),off,rows⟩
    geometry := ⟨x,root,caller,lane,part',?_⟩ }
  · intro y m
    refine opened (input.sites y m) hd (fun h => payload_off nd y m z.addr ?_ rfl)
    exact .tail _ (.tail _ (List.mem_append_right _ (Finset.mem_toList.mpr (Finmap.mem_keys.mpr h))))
  · intro y m back ok
    obtain ⟨_,_,_,paths⟩ := input.live
    rw [agree _ m _ ok,same _ m]
    exact paths y m back ok
  filter_upwards [geo] with τ win
  obtain ⟨g,eq⟩ := win
  refine ⟨{ g with opening := t.heap, aligned := map_pairs g.aligned ?_ },rfl⟩
  intro band y m pair
  refine ⟨pair.1,?_⟩
  have stops := pair.2
  rw [eq] at stops
  unfold OpeningStops at stops ⊢
  generalize openingSlice _ _ _ _ = triple at stops ⊢
  obtain ⟨_,_,_⟩ := triple
  intro back ok
  rw [agree _ m _ ok,same _ m]
  exact stops back ok

end DCH.Unified.Merger.DisjointCoreTwoPhase.HeaderFrame
