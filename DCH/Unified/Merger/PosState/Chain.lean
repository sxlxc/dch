module

public import DCH.Unified.Merger.PosState.Unindex
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PosState
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine DirectLinks
open FingerTree24Mut (Step)
open scoped Classical

namespace Shrink
open PerturbCmp Release

inductive Chain (tag : Tag) : List Cell → Rows 10 → Prop where
  | nil : Chain tag [] ∅
  | cons {xs h} (c : Cell) (j : ℕ) (tl : Chain tag xs h)
      (free : j ∉ h) (away : c.addr ∉ h.insert j (pointRow c.point tag)) :
      Chain tag (c::xs) ((h.insert j (pointRow c.point tag)).insert c.addr
        (locatorRow c.base j (head xs)))

variable {d : Directory} {xs : List Cell} {h g : Rows 10} {tag : Tag} {ps : List Point}

theorem Chain.rep (a : Chain tag xs h) (based : Based d xs) (pts : xs.map Cell.point = ps) :
    ChainRep d tag ps xs h := by
  subst ps
  induction a with
  | nil => exact ⟨rfl,based,by simp,by simp,trivial,by simp,by simp⟩
  | @cons xs h c j tl free away ih =>
    have old := ih (fun _ m => based _ (.tail _ m))
    let y := (h.insert j (pointRow c.point tag)).insert c.addr (locatorRow c.base j (head xs))
    have inc (i) (mi : i ∈ h) : y.lookup i = h.lookup i := by
      have nj : i ≠ j := fun e => free (e ▸ mi)
      have nc : i ≠ c.addr := fun e => away (Finmap.mem_insert.mpr (.inr (e ▸ mi)))
      rw [Finmap.lookup_insert_of_ne _ nc,Finmap.lookup_insert_of_ne _ nj]
    have jc : j ≠ c.addr := fun e => away (Finmap.mem_insert.mpr (.inl e.symm))
    refine ⟨rfl,based,?_,?_,⟨⟨_,Finmap.lookup_insert _,rfl,rfl⟩,trivial,
      old.source (fun i m => inc _ (Finmap.mem_keys.mp m))⟩,?_,?_⟩
    · rw [List.map_cons,List.nodup_cons]
      refine ⟨?_,old.unique⟩
      intro m
      obtain ⟨x,m,e⟩ := List.mem_map.mp m
      exact away (Finmap.mem_insert.mpr (.inr (e ▸ Finmap.mem_keys.mp (old.mem m))))
    · rw [keys_insert_card_of_notMem _ (fun m => away (Finmap.mem_keys.mp m)),
        keys_insert_card_of_notMem _ (fun m => free (Finmap.mem_keys.mp m)),old.size]
      simp only [List.length_map,List.length_cons];omega
    · intro x m
      rcases List.mem_cons.mp m with rfl|m
      · exact ⟨_,_,Finmap.lookup_insert _,(Finmap.lookup_insert_of_ne _ jc).trans (Finmap.lookup_insert _)⟩
      obtain ⟨k,w,l,r⟩ := old.rows _ m
      exact ⟨k,w,(inc _ (Finmap.mem_of_lookup_eq_some l)).trans l,
        (inc _ (Finmap.mem_of_lookup_eq_some r)).trans r⟩
    intro i m
    rw [keys_insert_eq,keys_insert_eq,Finset.mem_insert,Finset.mem_insert] at m
    rcases m with rfl|rfl|m
    · exact ⟨c,List.mem_cons_self,.inl rfl⟩
    · exact ⟨c,List.mem_cons_self,.inr ⟨_,Finmap.lookup_insert _⟩⟩
    obtain ⟨x,mx,e|⟨w,l⟩⟩ := old.cover _ m
    · exact ⟨x,.tail _ mx,.inl e⟩
    exact ⟨x,.tail _ mx,.inr ⟨w,(inc _ (Finmap.mem_of_lookup_eq_some l)).trans l⟩⟩

theorem build (k : Cell → ℕ) (src : Copy.Source h (.report 1) xs)
    (rows : ∀ c ∈ xs, ∃ w, h.lookup c.addr = some (locatorRow c.base (k c) w) ∧
      h.lookup (k c) = some (pointRow c.point tag))
    (nd : (ids k xs).Nodup) :
    ∃ g, Chain tag xs g ∧ g.keys = (ids k xs).toFinset ∧ Seed.Contains g h := by
  induction xs with
  | nil => exact ⟨∅,.nil,by simp [ids],by simp [Seed.Contains]⟩
  | cons c cs ih =>
    obtain ⟨⟨v,l,_,n⟩,_,tail⟩ := src
    obtain ⟨w,rd,b⟩ := rows c List.mem_cons_self
    obtain rfl := Option.some.inj (l.symm.trans rd)
    change w = head cs at n
    subst w
    change (c.addr :: k c :: ids k cs).Nodup at nd
    rw [List.nodup_cons,List.nodup_cons] at nd
    obtain ⟨g,ch,keys,inc⟩ := ih tail (fun _ m => rows _ (.tail _ m)) nd.2.2
    have free : k c ∉ g := by rw [← Finmap.mem_keys,keys,List.mem_toFinset];exact nd.2.1
    have away : c.addr ∉ g.insert (k c) (pointRow c.point tag) := by
      rw [← Finmap.mem_keys,keys_insert_eq,keys,← List.toFinset_cons,List.mem_toFinset];exact nd.1
    refine ⟨_,.cons c (k c) ch free away,?_,?_⟩
    · rw [keys_insert_eq,keys_insert_eq,keys];simp [ids]
    intro i r lk
    by_cases e : i = c.addr
    · subst i;rw [Finmap.lookup_insert] at lk;exact l.trans lk
    rw [Finmap.lookup_insert_of_ne _ e] at lk
    by_cases p : i = k c
    · subst i;rw [Finmap.lookup_insert] at lk;exact b.trans lk
    rw [Finmap.lookup_insert_of_ne _ p] at lk
    exact inc _ _ lk

end Shrink

end DCH.Unified.Merger.PosState
