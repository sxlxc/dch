module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseModel
import Mathlib.Tactic

/-! Physical invariant while advancing across a range. Processed
vertices have scalar marks. Cuts outside the range keep both pins. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreCreate SymbolicCreate
open TieBookWrapper (Heap Row Split Mem Code Micro)
open FingerTree24Mut (Step)
open PerturbCmp Filter
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {h g f : Heap} {root i j : ℕ} {d : Bool} {l r v : Loc} {vs : List Loc}
  {top : Option ℕ} {s : Mem} {c : Cut}

variable {p q : Option ℕ} {a z : Loc} {x : Data} {pre tail : List Loc}

open DisjointCoreWindow
variable {cs left right : List Cut} {u : Cut} {b : Bool} {row : Row}

open Chord
variable {I : Params → Inputs} {y : Loc} {xs ys past mid rest : List Loc}
  {base : Heap} {gone : List Cut} {n : ℕ}


structure Frame (x : Data) (h : Heap) (root : ℕ) (d : Bool) (past : List Loc)
    (gone cs : List Cut) (g : Heap) : Prop where
  state : State x root h
  deck : Stable h g root d cs
  order : (gone ++ cs).Perm (x.cuts d)
  seen : ∀ c ∈ gone, ∀ v ∈ x.lane d, v.shortcut = some c.addr → v ∈ past
  mask : Outside x root d h g past
  model : ∃ k, Removed root d h (x.cuts d) gone cs k ∧ agrees root (x.cuts d) g k
  covered : ∀ v ∈ past, ∀ i, v.shortcut = some i → i ∈ gone.map Cut.addr

theorem Frame.init (a : State x root h) (links : Links h root d (x.cuts d))
    (mask : Compressed x h g) : Frame x h root d [] [] (x.cuts d) g := by
  have fixed (i) (m : i ∈ root :: (x.cuts d).flatMap Cut.ids) : g.lookup i = h.lookup i := by
    apply mask.outside
    intro bad
    obtain ⟨v,mv,rfl⟩ := List.mem_map.mp bad
    rcases List.mem_append.mp mv with p|p <;> exact (off_addr a p).1 m
  have stable : Stable h h root d (x.cuts d) := ⟨links,fun _ _ _ _ => id⟩
  refine ⟨a,stable.transfer fixed,List.Perm.refl _,by simp,?_,⟨h,.init,fixed⟩,by simp⟩
  intro i _
  rw [mask.lookup]
  cases h.lookup i <;> simp [compress,Shaded]

theorem Frame.sub (fr : Frame x h root d past gone cs g) : cs ⊆ x.cuts d :=
  fun _ m => fr.order.subset (List.mem_append_right _ m)

theorem Frame.pending (fr : Frame x h root d past gone cs g)
    (mc : c ∈ x.cuts d) (mv : v ∈ x.lane d) (mark : v.shortcut = some c.addr)
    (fresh : v ∉ past) : c ∈ cs :=
  (List.mem_append.mp (fr.order.symm.subset mc)).resolve_left
    (fun hit => fresh (fr.seen _ hit _ mv mark))

theorem Frame.read (fr : Frame x h root d past gone cs g)
    (m : v ∈ x.lane d) (lk : h.lookup v.addr = some row) :
    g.lookup v.addr = some (compress (Shaded x past) v.addr row) := by
  rw [fr.mask _ (off_addr fr.state m).1,lk];rfl

theorem Frame.cache (fr : Frame x h root d past gone cs g)
    (inc : past ⊆ x.lane d) (m : v ∈ x.lane d) :
    g.lookup v.cache = h.lookup v.cache := by
  have off := (off_addr (b:=d) fr.state m).2
  have ne : ¬Shaded x past v.cache := by
    rintro (hidden|hit)
    · exact off.2 hidden.addr
    obtain ⟨_,mv,eq⟩ := List.mem_map.mp hit
    exact off.2 (List.mem_map.mpr ⟨_,mem_all (inc mv),eq⟩)
  rw [fr.mask _ off.1]
  cases h.lookup v.cache <;> simp [compress,ne]

theorem Frame.exposed (fr : Frame x h root d past gone cs g)
    (m : v ∈ x.lane d) (free : ¬Deep x v.addr) (unseen : v.addr ∉ past.map Loc.addr) :
    g.lookup v.addr = h.lookup v.addr := by
  have ne : ¬Shaded x past v.addr := not_or.mpr ⟨free,unseen⟩
  rw [fr.mask _ (off_addr fr.state m).1]
  cases h.lookup v.addr <;> simp [compress,ne]

theorem sub_deck (sub : cs ⊆ x.cuts d) :
    root :: cs.flatMap Cut.ids ⊆ root :: (x.cuts d).flatMap Cut.ids := by
  intro i m
  rcases List.mem_cons.mp m with rfl|m
  · exact List.mem_cons_self
  obtain ⟨_,hit,p⟩ := List.mem_flatMap.mp m
  exact .tail _ (List.mem_flatMap.mpr ⟨_,sub hit,p⟩)

theorem Frame.extend (fr : Frame x h root d past gone cs g) (m : v ∈ x.lane d)
    (exposed : v.shortcut = none) :
    Frame x h root d (past++[v]) gone cs (deep g v) :=
  ⟨fr.state,fr.deck.deep (fun hit => (off_addr fr.state m).1 (sub_deck fr.sub hit)),fr.order,
    fun _ p _ n mark => List.mem_append_left _ (fr.seen _ p _ n mark),fr.mask.advance v,by
      obtain ⟨_,del,agree⟩ := fr.model
      exact ⟨_,del,agree.deep (off_addr fr.state m).1⟩,by
      intro w mw i eq
      rcases List.mem_append.mp mw with n|n
      · exact fr.covered w n i eq
      obtain rfl := List.mem_singleton.mp n
      cases exposed.symm.trans eq⟩

theorem Frame.splice (fr : Frame x h root d past gone (left ++ c::right) g)
    (lane : x.lane d = pre ++ l::(mid ++ r::tail))
    (br : Bracket (x.lane d) c l r) (mark : ∀ v ∈ mid, v.shortcut = some c.addr)
    (first : mid.head? = some y) (last : mid.getLast? = some z) :
    Frame x h root d (past++mid) (gone++[c]) (left++right)
      (retired g root d c (left.map Cut.addr).getLast? (right.map Cut.addr).head? y z) := by
  have next : Outside x root d h (CutList.drop g root d left c right) past := by
    intro i off
    exact (away (fun m => off (sub_deck fr.sub m))).trans (fr.mask _ off)
  have addr (v) (mv : v ∈ mid) : v.addr ∉ root :: (left++right).flatMap Cut.ids := by
    have sub : left++right ⊆ x.cuts d := by
      intro w m
      apply fr.sub
      simp at m ⊢;tauto
    have live : v ∈ x.lane d := by simp [lane,mv]
    exact fun hit => (off_addr fr.state live).1 (sub_deck sub hit)
  have off (v) (mv : v ∈ mid) : v.addr ∉ root :: (x.cuts d).flatMap Cut.ids :=
    (off_addr (d:=d) fr.state (v:=v) (by simp [lane,mv])).1
  obtain ⟨k,del,agree⟩ := fr.model
  refine ⟨fr.state,(fr.deck.drop.deep (addr _ (List.mem_of_head? first))).deep
    (addr _ (List.mem_of_getLast? last)),?_,?_,next.coalesce lane mark first last,
    ⟨_,del.drop,((agree.drop d left right c).deep (off _ (List.mem_of_head? first))).deep
      (off _ (List.mem_of_getLast? last))⟩,?_⟩
  · rw [List.append_assoc,List.singleton_append]
    exact (List.Perm.append_left gone (List.perm_middle.symm)).trans fr.order
  · intro u mu v mv eq
    rcases List.mem_append.mp mu with m|m
    · exact List.mem_append_left _ (fr.seen u m v mv eq)
    obtain rfl := List.mem_singleton.mp m
    exact List.mem_append_right _ (all_inside lane br mv eq)
  intro w mw i eq
  rw [List.map_append]
  rcases List.mem_append.mp mw with old|new
  · exact List.mem_append_left _ (fr.covered _ old _ eq)
  cases Option.some.inj (eq.symm.trans (mark _ new))
  exact List.mem_append_right _ List.mem_cons_self

end DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse
