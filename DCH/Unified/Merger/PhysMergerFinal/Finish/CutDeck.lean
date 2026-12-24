module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.PrepareSlice
public import DCH.Unified.Merger.PhysMergerFinal.Provenance.Work
import Mathlib.Tactic

/-! Physical links after the edit agree with the ordinary cut deck.
The two fields carrying guard caches may differ. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow PerturbCmp Filter SpineCore SpineFront
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open scoped Classical
open ArchivePath TaggedLane Crossing CutList Extract
namespace Retiring
variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u u' : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f owned ext : Heap} {s : ArchivePath.State}
  {x data : Data} {a : Anchors} {lo hi : Loc} {rows : List (Bool × SiteData)} {l r : List ℕ}
  {vs : List Loc}
variable {base g k dst before rawHeap : Heap} {tab : IncidentTable} {ws : Port → Word}
  {mid : Machine} {d : Bool} {v z : Loc} {i : ℕ} {row : Row} {c : Cut}
  {gone : Finset Cut} {cs : List Cut}


def Fields (h g : Heap) (i : ℕ) (j : Fin 10 → Prop) :=
  ∀ r, h.lookup i = some r → ∃ q, g.lookup i = some q ∧ ∀ f, j f → q f = r f

variable {P : Fin 10 → Prop}

theorem Fields.trans (m : Fields h g i P) (n : Fields g k i P) : Fields h k i P := by
  intro r rd
  obtain ⟨q,lk,fields⟩ := m _ rd
  obtain ⟨_,out,more⟩ := n _ lk
  exact ⟨_,out,fun f mf => (more _ mf).trans (fields _ mf)⟩

theorem Fields.of_eq (eq : g.lookup i = h.lookup i) : Fields h g i P :=
  fun _ rd => ⟨_,eq.trans rd,fun _ _ => rfl⟩

theorem Fields.update (m : Fields h g i P) (o : Option ℕ) (j : Fin 10) (w : Word) :
    Fields (updField h o j w) (updField g o j w) i P := by
  by_cases eq : o = some i
  · subst o
    intro r rd
    cases e : h.lookup i with
    | none => simp [updField,e] at rd
    | some q =>
      obtain ⟨_,lk,fields⟩ := m _ e
      cases Option.some.inj (rd.symm.trans (updField_lookup_self j w e))
      exact ⟨_,updField_lookup_self j w lk,fun f mf => by simp [Function.update_apply,fields f mf]⟩
  exact fun _ rd => by
    obtain ⟨_,lk,fields⟩ := m _ ((updField_lookup_ne _ _ eq).symm.trans rd)
    exact ⟨_,(updField_lookup_ne _ _ eq).trans lk,fields⟩

theorem Fields.erase_one (m : Fields h g i P) (k : ℕ) : Fields (h.erase k) (g.erase k) i P := by
  by_cases e : i = k
  · subst k; intro r rd; simp at rd
  intro r rd
  obtain ⟨_,lk,fields⟩ := m r ((Finmap.lookup_erase_ne e).symm.trans rd)
  exact ⟨_,(Finmap.lookup_erase_ne e).trans lk,fields⟩

theorem Fields.drop (m : Fields h g i P) (root : ℕ) (d : Bool) (l : List Cut)
    (c : Cut) (r : List Cut) :
    Fields (CutList.drop h root d l c r) (CutList.drop g root d l c r) i P := by
  unfold CutList.drop unlinkedCut erasedHead
  apply Fields.erase_one
  apply Fields.erase_one
  apply Fields.erase_one
  apply Fields.update
  unfold bypassCut
  split <;> exact m.update _ _ _

def heads (j : Fin 10) := 6 ≤ j.val ∧ j.val < 8
def body (j : Fin 10) := j.val < 8

def Matches (h g : Heap) (root : ℕ) (cs : List Cut) :=
  Fields h g root heads ∧ ∀ c ∈ cs, Fields h g c.addr body

def Shadow (root : ℕ) (d : Bool) (cs : List Cut) (h : Heap) :=
  ∃ g, Deck g root d cs ∧ Matches g h root cs

theorem Shadow.trans (a : Shadow root d cs h) (b : Matches h g root cs) :
    Shadow root d cs g := by
  obtain ⟨_,deck,top,cuts⟩ := a
  exact ⟨_,deck,top.trans b.1,fun c mc => (cuts c mc).trans (b.2 c mc)⟩

theorem graph_deck (a : Graph x root base) (d : Bool) : Deck base root d (x.cuts d) := by
  have nd : (root :: (x.cuts d).flatMap Cut.ids).Nodup := by
    obtain ⟨nr,nd⟩ := List.nodup_cons.mp a.unique
    have cuts := (List.nodup_append.mp (List.nodup_append.mp nd).1).2.1
    rw [List.flatMap_append] at cuts
    refine List.nodup_cons.mpr ⟨fun m => nr (List.mem_append_left _ (List.mem_append_right _ ?_)),?_⟩
    · obtain ⟨c,mc,n⟩ := List.mem_flatMap.mp m
      exact List.mem_flatMap.mpr ⟨_,Cut.both mc,n⟩
    cases d
    · exact (List.nodup_append.mp cuts).1
    exact (List.nodup_append.mp cuts).2.1
  apply Deck.make nd _ ⟨_,a.header,by cases d <;> rfl⟩ (fun i hi => ((a.lanes d).cut i hi).2.2)
  intro c m
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp m
  exact ⟨((a.lanes d).cut i hi).1,((a.lanes d).cut i hi).2.1⟩

theorem sep_cuts (a : Graph x root base) (d : Bool) :
    List.Disjoint ((x.cuts d).flatMap Cut.ids) ((x.cuts (!d)).flatMap Cut.ids) := by
  have nd := (List.nodup_append.mp (List.nodup_append.mp (List.nodup_cons.mp a.unique).2).1).2.1
  rw [List.flatMap_append] at nd
  cases d
  · exact fun _ m n => (List.nodup_append.mp nd).2.2 _ m _ n rfl
  exact fun _ m n => (List.nodup_append.mp nd).2.2 _ n _ m rfl

theorem dropped (graph : Graph x root base) (step : DroppedCut root x b gone h g)
    (old : Matches base h root (x.cuts d)) :
    Shadow root d (retainedCuts x b gone d) g := by
  rcases step with ⟨rfl,rfl⟩|⟨c,pre,tail,span,rfl,rfl⟩
  · simpa [retainedCuts] using (show Shadow root d (x.cuts d) g from ⟨base,graph_deck graph d,old⟩)
  refine ⟨CutList.drop base root b pre c tail,?_,old.1.drop _ _ _ _ _,fun z m =>
    (old.2 z (retained_mem.mp m).1).drop _ _ _ _ _⟩
  have deck := graph_deck graph b
  have dis := sep_cuts graph b
  rw [span] at deck dis
  by_cases e : d = b
  · subst d
    have nd := List.Nodup.of_map Cut.addr (List.nodup_cons.mp deck.unique).2
    have split := List.nodup_append.mp nd
    have off : c ∉ pre := fun m => split.2.2 _ m _ List.mem_cons_self rfl
    have miss := (List.nodup_cons.mp split.2.1).1
    have left : pre.filter (fun z => decide (z ∉ ({c} : Finset Cut))) = pre := by
      apply List.filter_eq_self.mpr
      intro z mz
      simp only [decide_eq_true_eq,Finset.mem_singleton]
      rintro rfl;exact off mz
    have right : tail.filter (fun z => decide (z ∉ ({c} : Finset Cut))) = tail := by
      apply List.filter_eq_self.mpr
      intro z mz
      simp only [decide_eq_true_eq,Finset.mem_singleton]
      rintro rfl;exact miss mz
    rw [retainedCuts,ite_eq_left rfl,span,List.filter_append,left,List.filter_cons,right]
    simpa using deck.erase
  have ne : d = !b := by cases d <;> cases b <;> first | rfl | contradiction
  rw [retainedCuts,ite_eq_right e,ne]
  exact deck.other (graph_deck graph _) dis

end Retiring
end DCH.Unified.Merger.PhysMergerFinal.Finish
