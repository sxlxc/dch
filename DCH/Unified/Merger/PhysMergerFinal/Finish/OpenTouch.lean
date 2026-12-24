module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenConcatenate
import Mathlib.Tactic

/-! Frame lemmas for joining wing lists and preserving the sites they contain. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Split)
open FingerTree24Mut (Step)
open TwoPhaseEngine Fusion MergerBands
open Refine (StackRows stackHead)
open DCH.Unified.JoinDelete
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 600000
namespace WingChain
variable {s t : Small} {f g h : Heap} {z y : SiteData} {p q r : Word}
  {xs ys zs : List SiteData}

open CutList
variable {i j : Fin 10}

variable {x : SiteData} {a b : Row}

structure Touch (h g : Heap) (i j : Fin 10) (zs : List SiteData) : Prop where
  keys : g.keys = h.keys
  away : ∀ k ∉ zs.map SiteData.addr, g.lookup k = h.lookup k
  fields : ∀ k v, h.lookup k = some v →
    ∃ w, g.lookup k = some w ∧ ∀ u : Fin 10, u ≠ i → u ≠ j → w u = v u

theorem Touch.idle (h : Heap) (i j : Fin 10) (zs : List SiteData) :
    Touch h h i j zs := ⟨rfl,fun _ _ => rfl,fun _ _ lk => ⟨_,lk,fun _ _ _ => rfl⟩⟩

theorem Touch.both (rd : h.lookup x.addr = some a) (lk : h.lookup y.addr = some b) :
    Touch h (setBoth h i j x y a b) i j ((xs ++ [x]) ++ y::ys) := by
  have mx : x.addr ∈ h := Finmap.mem_of_lookup_eq_some rd
  have my : y.addr ∈ h := Finmap.mem_of_lookup_eq_some lk
  constructor
  · ext k
    rw [Finmap.mem_keys,Finmap.mem_keys,setBoth,Finmap.mem_insert,Finmap.mem_insert]
    exact ⟨fun m => m.elim (fun e => e.symm ▸ my)
      (fun v => v.elim (fun e => e.symm ▸ mx) id),fun m => .inr (.inr m)⟩
  · intro k off
    have hy : k ≠ y.addr := by rintro rfl;simp at off
    have hx : k ≠ x.addr := by rintro rfl;simp at off
    rw [setBoth,Finmap.lookup_insert_of_ne _ hy,Finmap.lookup_insert_of_ne _ hx]

  intro k v rd'
  unfold setBoth
  by_cases hy : k = y.addr
  · subst k
    obtain rfl : v = b := Option.some.inj (rd'.symm.trans lk)
    exact ⟨_,Finmap.lookup_insert _,fun _ no _ => Function.update_of_ne no _ _⟩
  rw [Finmap.lookup_insert_of_ne _ hy]
  by_cases hx : k = x.addr
  · subst k
    obtain rfl : v = a := Option.some.inj (rd'.symm.trans rd)
    exact ⟨_,Finmap.lookup_insert _,fun _ _ no => Function.update_of_ne no _ _⟩
  exact ⟨_,(Finmap.lookup_insert_of_ne _ hx).trans rd',fun _ _ _ => rfl⟩

theorem Touch.chain {l r : Fin 10} (m : Touch h g i j zs) (seq : Chain h l r xs)
    (a : l ≠ i) (b : l ≠ j) (c : r ≠ i) (d : r ≠ j) : Chain g l r xs := by
  intro pre z post eq
  obtain ⟨_,rd,left,right⟩ := seq _ _ _ eq
  obtain ⟨_,lk,ok⟩ := m.fields _ _ rd
  exact ⟨_,lk,(ok _ a b).trans left,(ok _ c d).trans right⟩

theorem Touch.still (m : Touch h g i j zs) (seq : Chain h i j xs)
    (off : List.Disjoint (xs.map SiteData.addr) (zs.map SiteData.addr)) : Chain g i j xs := by
  intro pre z post eq
  obtain ⟨_,rd,left,right⟩ := seq _ _ _ eq
  have mem : z.addr ∈ xs.map SiteData.addr := List.mem_map.mpr ⟨_,by rw [eq];simp,rfl⟩
  exact ⟨_,(m.away _ (fun hit => off mem hit)).trans rd,left,right⟩

theorem Touch.extend (m : Touch h g i j zs) (inc : zs ⊆ xs) : Touch h g i j xs :=
  ⟨m.keys,fun _ off => m.away _ (fun hit => off (List.map_subset _ inc hit)),m.fields⟩

theorem Touch.restore (m : Touch h g i j zs) (reg : Region h f (zs.flatMap SiteData.ids)) :
    Region g f (zs.flatMap SiteData.ids) :=
  reg.update m.keys (fun _ ex => m.away _ (fun u => reg.free _ ((headers _).subset u) ex))

def Allowed (i : Fin 10) := i = 0 ∨ i = 1 ∨ i = 7 ∨ i = 8

theorem row_eq {o d : Word} (v : Row) (l : Allowed i) (r : Allowed j)
    (eq : ∀ k : Fin 10, k ≠ i → k ≠ j → v k = siteRow z p q o d .nil k) :
    v = siteRow z (v 0) (v 1) (v 7) (v 8) := by
  have keep (k : Fin 10) (safe : ¬Allowed k) : v k = siteRow z p q o d .nil k := by
    apply eq
    · exact fun e => safe (e.symm ▸ l)
    exact fun e => safe (e.symm ▸ r)
  funext k
  by_cases no : Allowed k
  · rcases no with rfl|rfl|rfl|rfl <;> rfl
  rw [keep k no]
  fin_cases k <;> simp [Allowed,siteRow] at no ⊢

theorem Touch.site (touch : Touch h g i j zs) (nd : (zs.flatMap SiteData.ids).Nodup)
    (l : Allowed i) (r : Allowed j) (m : z ∈ zs) (a : LinkedSite h z) : LinkedSite g z := by
  have fixed (i) (hit : i ∈ contentKeys z) : g.lookup i = h.lookup i := by
    apply touch.away
    intro near
    obtain ⟨w,mw,rfl⟩ := List.mem_map.mp near
    have dis := (List.nodup_append.mp ((split_all _).nodup_iff.mp nd)).2.2
    exact dis _ (List.mem_flatMap.mpr ⟨w,mw,by simp [controlKeys]⟩) _
      (List.mem_flatMap.mpr ⟨z,m,hit⟩) rfl
  obtain ⟨p,q,o,d,lk⟩ := a.header
  obtain ⟨u,read,ok⟩ := touch.fields _ _ lk
  refine ⟨⟨u 0,u 1,u 7,u 8,read.trans (congrArg some ?_)⟩,
    (fixed _ (by simp [contentKeys])).trans a.low,(fixed _ (by simp [contentKeys])).trans a.high,
    ?_,?_,a.closed,a.splitter⟩
  · exact row_eq _ l r ok
  · intro l hit
    refine (fixed _ ?_).trans (a.lines _ hit)
    rcases hit with lo|hi
    · simp [contentKeys,show z.lo.line = some l from lo]
    simp [contentKeys,show z.hi.line = some l from hi]
  intro i r read
  exact (fixed _ (List.mem_append_right _ (Finset.mem_toList.mpr
    (Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some read))))).trans (a.tree _ _ read)

end WingChain
end DCH.Unified.Merger.PhysMergerFinal.Finish
