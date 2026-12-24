module

public import DCH.IntervalTree.UnifiedCost
public import DCH.IntervalTree.SeedSpace
import Mathlib.Tactic

/-! Space of a mutable fixed-capacity interval tree. A stale line's
incidence slots may be retained until the epoch ends. Count every
issued ticket, every routing record, node extent and intrusive-list
head, and the space of every physical secondary heap and its registry. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree.BTree.Addressed

def dirWords {α} : Directory α → ℕ
  | .tip _ => 4
  | .fork _ _ _ l r => 6+dirWords l+dirWords r

theorem dir_space {α} (d : Directory α) : dirWords d+6=10*d.page.entries.length := by
  induction d with
  | tip => rfl
  | fork l h k a b ia ib =>
    change 6+dirWords a+dirWords b+6=10*(a.page.entries++b.page.entries).length
    rw [List.length_append,Nat.mul_add]; omega

def routeWords : (h : ℕ) → Tree h → ℕ
  | 0,_ => 17
  | h+1,t => 18+dirWords t.2.dir+(t.2.entries.map (fun c => routeWords h c.data)).sum

theorem route_space (h : ℕ) (t : Tree h) : routeWords h t+10≤28*(labels h t).length := by
  induction h with
  | zero => exact (by decide : 17+10≤28*1)
  | succ h ih =>
    have work (cs : List (Child (Tree h))) : (cs.map (fun c => routeWords h c.data)).sum+10*cs.length ≤
        28*(cs.flatMap (fun c => labels h c.data)).length := by
      induction cs with
      | nil => rfl
      | cons a xs rest =>
        have first := ih a.data
        simp only [List.map_cons,List.sum_cons,List.length_cons,List.flatMap_cons,List.length_append]
        rw [Nat.mul_add, Nat.mul_succ]; omega
    have fromKids := work t.2.entries
    have page := dir_space t.2.dir
    change dirWords t.2.dir+6=10*t.2.entries.length at page
    change 18+dirWords t.2.dir+_+10≤28*((t.2.entries.flatMap (fun c => labels h c.data)).length+1)
    rw [Nat.mul_succ]; omega

theorem label_count (h : ℕ) (t : Tree h) : (labels h t).length=Cached.nodes h (forget h t) := by
  induction h with
  | zero => rfl
  | succ h ih =>
    change (t.2.entries.flatMap (fun c => labels h c.data)).length+1=1+((t.2.map (forget h)).entries.map _).sum
    simp [Store.map_entries,List.length_flatMap,Child.map,Function.comp_def,ih,Nat.add_comm]

def Root.routeWords : Root → ℕ | .empty => 1 | .live h t => Addressed.routeWords h t

theorem root_space {g} (hg : 2≤g) (s : State) (v : s.Valid g) :
    s.root.labels.length≤2*s.root.forget.keys.length ∧ s.root.routeWords≤28*s.root.labels.length+1 := by
  have base := (Cached.Root.bounds hg s.root.forget v.1).2.1
  cases eq : s.root with
  | empty => exact ⟨le_rfl,le_rfl⟩
  | live h t =>
    change (labels h t).length≤_ ∧ routeWords h t≤28*(labels h t).length+1
    have cost := route_space h t
    rw [eq] at base; change Cached.nodes h (forget h t)≤_ at base
    rw [←label_count] at base; exact ⟨base,by omega⟩

end DCH.IntervalTree.BTree.Addressed

namespace DCH.IntervalTree.Maintenance
open BTree Parametric Finset BucketMemory
open scoped Classical
variable {H : Type} {D : ℕ→ℕ}

/-- Three (owner,previous,next) incidence records, chunk bounds, and a
ticket slot per issued line. The endpoint tree includes three sentinel
list heads per address and the geometric extrema. -/
def mutableWords (hp : VerticalHeap H D) (s : Mutable H) (issued : ℕ) :=
  12*issued+s.endpoints.root.routeWords+2+
    ∑ u ∈ s.endpoints.root.labels.toFinset, Seed.words hp (s.db.heaps u)

theorem stage_space {g pool rs tag} (hg : 2≤g) (hp : VerticalHeap H D) (point : ℕ→Point) (s : Mutable H)
    (w : Stage g hp point tag s pool rs) (issued : ℕ) (enough : pool.card ≤ issued) :
    mutableWords hp s issued ≤ (2*hp.factor+50)*(issued+2*s.endpoints.root.forget.keys.length+1) := by
  obtain ⟨_,v,_⟩ := w.valid
  let ls := s.endpoints.root.labels.toFinset
  have ⟨small,base⟩ := Addressed.root_space hg s.endpoints v.tree
  have names : ls.card≤2*s.endpoints.root.forget.keys.length := (List.toFinset_card_le _).trans small
  let mapOwner (i : ℕ) := (s.db.links.actual.owner i).getD 0
  have bucket (u) : (s.db.heaps u).epoch.live ≤ (pool.filter (fun i => mapOwner i=u)).card := by
    have raw := (v.store.2.1 u).2.1
    change (contents s.db u).card=_ at raw; rw [←raw]
    apply (card_le_card (t:=((pool.filter (fun i => mapOwner i=u)).image point)) ?_).trans card_image_le
    intro p member; obtain ⟨i,here,rfl⟩ := (v.store.2.2 _ _).mp member
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨w.scope i u here,by simp [mapOwner,here]⟩,rfl⟩
  have count := (sum_le_sum (s:=ls) (fun u _ => bucket u)).trans ((sum_card_fiberwise_eq_card_filter pool ls mapOwner).le.trans (card_le_card (filter_subset ..)))
  have heaps := sum_le_sum (s:=ls) (fun u _ => SecondaryStore.space_bound hp (v.store.2.1 u))
  change (∑ u ∈ ls, Seed.words hp (s.db.heaps u))≤∑ u ∈ ls,(2*hp.factor+3)*((s.db.heaps u).epoch.live+1) at heaps
  rw [←mul_sum,sum_add_distrib] at heaps
  simp only [sum_const,nsmul_eq_mul,mul_one] at heaps
  have total := Nat.mul_le_mul_left (2*hp.factor+3) (show (∑ u ∈ ls,(s.db.heaps u).epoch.live)+ls.card ≤ issued+2*s.endpoints.root.forget.keys.length by omega)
  change 12*issued+s.endpoints.root.routeWords+2+_≤_
  change 12*issued+s.endpoints.root.routeWords+2+(∑ u ∈ ls,Seed.words hp (s.db.heaps u)) ≤ _
  nlinarith

end DCH.IntervalTree.Maintenance
