module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseRepin
import Mathlib.Tactic

/-! Precisely which pointers change when reinstating incoming pins. -/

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

open MarkerGap
variable {S T : Finset Point} {H : Finset Shortcut} {gap : MarkerGap S T H}
  {w : Shortcut} {τ : Params}



variable {job : Job}

theorem putPins_off (off : i ∉ vs.map Loc.cache) :
    (putPins job vs h).lookup i = h.lookup i := by
  induction vs generalizing h with
  | nil => rfl
  | cons v vs ih =>
    simp only [List.map_cons,List.mem_cons,not_or] at off
    rw [putPins,ih off.2,setPin]
    exact updField_lookup_ne _ _ (fun e => off.1 (Option.some.inj e).symm)

theorem putPins_read (rd : h.lookup i = some row) :
    ∃ w, (putPins job vs h).lookup i = some w ∧ (∀ j, j ≠ 8 → w j = row j) ∧
      (w 8 = row 8 ∨ ∃ v ∈ vs, v.cache = i ∧ w 8 = .ptr (claim job v)) := by
  induction vs generalizing h row with
  | nil => exact ⟨_,rd,fun _ _ => rfl,.inl rfl⟩
  | cons v vs ih =>
    obtain ⟨u,lk,eq,pin⟩ := read_setPin (job:=job) (v:=v) rd
    obtain ⟨_,new,old,now⟩ := ih lk
    refine ⟨_,new,fun j ne => (old j ne).trans (eq j ne),?_⟩
    rcases now with same|⟨q,mq,here,set⟩
    · by_cases same' : i = v.cache
      · exact .inr ⟨v,List.mem_cons_self,same'.symm,same.trans (pin.trans (ite_eq_left same'))⟩
      exact .inl (same.trans (pin.trans (ite_eq_right same')))
    exact .inr ⟨_,List.mem_cons_of_mem _ mq,here,set⟩

theorem putPins_hit (rd : h.lookup v.cache = some row) (hit : v ∈ vs)
    (unique : ∀ w ∈ vs, w.cache = v.cache → w = v) :
    ∃ w, (putPins job vs h).lookup v.cache = some w ∧ w 8 = .ptr (claim job v) := by
  induction vs generalizing h row with
  | nil => contradiction
  | cons u us ih =>
    obtain ⟨m,lk,_,pin⟩ := read_setPin (job:=job) (v:=u) rd
    by_cases more : v ∈ us
    · exact ih lk more (fun w mw => unique w (List.mem_cons_of_mem _ mw))
    have same := (List.mem_cons.mp hit).resolve_right more
    subst u
    have off : v.cache ∉ us.map Loc.cache := by
      intro found
      obtain ⟨w,mw,eq⟩ := List.mem_map.mp found
      exact more ((unique w (List.mem_cons_of_mem _ mw) eq) ▸ mw)
    rw [putPins,putPins_off off]
    exact ⟨_,lk,pin.trans (ite_eq_left rfl)⟩

end DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse
