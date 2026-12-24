module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseRun
public import DCH.Unified.Merger.SpineCore.PinSupport
import Mathlib.Tactic

/-! Clearing a set of pins modifies only cache field eight and preserves the entire shortcut traversal input. -/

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

variable {k : Heap} {t : Mem}


open SpineCore

def rinse (h : Heap) : List Loc → Heap
  | [] => h
  | v :: vs => rinse (updField h (some v.cache) 8 .nil) vs

@[simp] theorem rinse_keys : (rinse h vs).keys = h.keys := by
  induction vs generalizing h with
  | nil => rfl
  | cons v vs ih => rw [rinse,ih,updField_keys]

theorem rinse_append : rinse h (xs ++ ys) = rinse (rinse h xs) ys := by
  induction xs generalizing h with
  | nil => rfl
  | cons v vs ih => rw [List.cons_append,rinse,rinse,ih]

theorem rinse_keep (off : i ∉ vs.map Loc.cache) : (rinse h vs).lookup i = h.lookup i := by
  induction vs generalizing h with
  | nil => rfl
  | cons v vs ih =>
    simp only [List.map_cons,List.mem_cons,not_or] at off
    rw [rinse,ih off.2]
    exact updField_lookup_ne _ _ (fun e => off.1 (Option.some.inj e).symm)

theorem rinse_read (rd : h.lookup i = some row) :
    ∃ w, (rinse h vs).lookup i = some w ∧ (∀ j, j ≠ 8 → w j = row j) ∧
      w 8 = (if i ∈ vs.map Loc.cache then .nil else row 8) := by
  induction vs generalizing h row with
  | nil => exact ⟨_,rd,fun _ _ => rfl,by simp⟩
  | cons v vs ih =>
    rw [rinse,List.map_cons]
    by_cases eq : i = v.cache
    · subst i
      obtain ⟨r,lk,old,last⟩ := ih (updField_lookup_self 8 .nil rd)
      exact ⟨_,lk,fun j ne => (old _ ne).trans (Function.update_of_ne ne ..),by simp [last]⟩
    obtain ⟨r,lk,old,last⟩ := ih ((updField_lookup_ne (optA:=some v.cache) 8 .nil
      (fun e => eq (Option.some.inj e).symm)).trans rd)
    exact ⟨_,lk,old,by simp [eq,last]⟩

theorem rinse_mask (a : Compressed x h g) : Compressed x (rinse h vs) (rinse g vs) := by
  induction vs generalizing h g with
  | nil => exact a
  | cons v vs ih =>
    rw [rinse,rinse]
    exact ih (a.update _ _ _ fun _ _ _ => by decide)

def Allowed (x : Data) (h : Heap) :=
  ∀ v ∈ x.all, ∀ row, h.lookup v.cache = some row → row 8 = .nil ∨ Enabled x v

theorem Allowed.rinse (p : Allowed x h) : Allowed x (Fuse.rinse h vs) := by
  intro v mv row rd
  obtain ⟨r,lk⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp
    (rinse_keys (h:=h) (vs:=vs) ▸ Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some rd)))
  obtain ⟨_,fresh,_,eq⟩ := rinse_read (vs:=vs) lk
  cases Option.some.inj (rd.symm.trans fresh)
  exact (p v mv _ lk).imp_left fun e => by simp [eq,e]

theorem Reusable.rinse (a : Reusable x I root h g) (inc : vs ⊆ x.lane d) :
    Reusable x I root (Fuse.rinse h vs) (Fuse.rinse g vs) := by
  have stable (b) : Stable h (Fuse.rinse h vs) root b (x.cuts b) := by
    have same : Stable h h root b (x.cuts b) := ⟨a.links b,fun _ _ _ _ => id⟩
    apply same.transfer
    intro i mi
    apply rinse_keep
    intro hit
    obtain ⟨v,mv,rfl⟩ := List.mem_map.mp hit
    exact (off_addr a.state (inc mv)).2.1 mi
  have clear (b) {v : Loc} (m : v ∈ x.lane b) : v.addr ∉ vs.map Loc.cache := by
    intro hit
    obtain ⟨u,mu,eq⟩ := List.mem_map.mp hit
    exact (off_addr (b:=d) a.state (inc mu)).2.2 (List.mem_map.mpr ⟨_,mem_all m,eq.symm⟩)
  refine ⟨⟨a.state.unique,?_,?_,?_,a.state.order,?_,a.state.marks⟩,
    a.geometry,fun b => (stable b).toLinks,rinse_mask a.compressed⟩
  · intro i m
    rw [← Finmap.mem_keys,rinse_keys]
    exact Finmap.mem_keys.mpr (a.state.live _ m)
  · intro b
    obtain ⟨row,lk,key⟩ := a.state.heads b
    refine ⟨_,(rinse_keep ?_).trans lk,key⟩
    intro m
    obtain ⟨v,mv,eq⟩ := List.mem_map.mp m
    exact (off_addr (b:=b) a.state (inc mv)).2.1 (List.mem_cons.mpr (.inl eq))
  · intro b
    refine ⟨(a.state.lanes b).unique,?_⟩
    intro i hi
    obtain ⟨side,virt,⟨_,lk,fields⟩,_,rd,old,link⟩ := (a.state.lanes b).cells _ hi
    obtain ⟨_,fr,eq,_⟩ := rinse_read (vs:=vs) rd
    refine ⟨side,virt,⟨_,(rinse_keep (clear b (List.getElem_mem hi))).trans lk,fields⟩,
      _,fr,fun j hj => (eq j ?_).trans (old _ hj),(eq 6 (by decide)).trans link⟩
    omega
  intro b c mc
  obtain ⟨l,r,br,pin⟩ := a.state.guards b c mc
  exact ⟨l,r,br,(stable b).pins _ mc _ _ pin⟩

end DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse
