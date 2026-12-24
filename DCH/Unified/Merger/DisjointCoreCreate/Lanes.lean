module
public import DCH.Unified.Merger.DisjointCoreCreate.PublicOrder
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreCreate
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore InitLane PerturbCmp CertRefine.PerturbBridge
open TieBookWrapper (Mem Heap Row Micro)
open MergerInit.Machine
open FingerTree24Mut (Step)
open scoped Classical

open DCH.JoinDelete.Physical (Directory)
variable {d : Directory} {I : Inputs} {h f k : Heap} {b : Bool}
  {l n : Word} {xs ys out : List Loc}

theorem row_at {p : Word} (rows : RowsAt d b true h p xs) (i : ℕ) (hi : i < xs.length) :
    let v := xs[i]
    v.side = b ∧ (v.base = none ↔ v.virtual = true) ∧ h.lookup v.cache = some (cacheRow v) ∧
    h.lookup v.addr = some (locRow v (if i = 0 then p else prev (ids xs) i)
      (next (ids xs) i) .nil .nil) := by
  induction xs generalizing i p with
  | nil => contradiction
  | cons x xs ih =>
    obtain ⟨side,base,_,_,cache,read,tail⟩ := rows
    cases i with
    | zero =>
      refine ⟨side,?_,cache,?_⟩
      · change x.base = none ↔ x.virtual = true
        rw [base,Loc.virtual,baseOf]
        cases x.point.tag <;> simp
      have e : next (ids (x::xs)) 0 = first xs := by cases xs <;> rfl
      simpa only [List.getElem_cons_zero,e,↓reduceIte] using read
    | succ i =>
      have e : prev (ids (x::xs)) (i+1) =
          if i = 0 then .ptr x.addr else prev (ids xs) i := by
        cases i with
        | zero => rfl
        | succ j =>
          cases xs with
          | nil => simp at hi
          | cons y ys => simp [prev,ids]
      have step := ih tail i (Nat.lt_of_succ_lt_succ hi)
      simp only [Nat.succ_ne_zero,↓reduceIte,e,List.getElem_cons_succ]
      exact step

theorem scalar_away {i : ℕ} {r : Row} {z : ℝ} (lr : h.lookup i = some r)
    (tag : r 2 = .scalar z) (ready : ∀ v ∈ out, Ready h v) : i ∉ ids out := by
  intro m
  obtain ⟨v,mv,rfl⟩ := List.mem_map.mp m
  obtain ⟨u,lk,ptr,_⟩ := (ready v mv).row
  rw [Option.some.inj (lk.symm.trans lr),tag] at ptr
  contradiction

/-- The two indexed lanes just after the hull pass, before any archive allocation. -/
def scanned (xs ys out : List Loc) : DisjointCore.Data :=
  ⟨lane xs ys,fun _ => [],fun _ => [],out,fun _ _ _ => none,none⟩

theorem lane_ready {vs : List Loc} (a : SourceView d I b f h l n vs k)
    (side : lane xs ys b = vs) (simple : (ids out).Nodup) (ready : ∀ v ∈ out, Ready h v) :
    Lane (scanned xs ys out) (doubly h out) b := by
  subst vs
  refine ⟨?_,⟨a.search.toLayout,?_⟩,fun i hi => by simp [scanned] at hi,⟨rfl,trivial⟩⟩
  · intro i hi
    obtain ⟨s,e,c,rd⟩ := row_at a.rows i hi
    have eq : (if i = 0 then Word.nil else prev (ids (lane xs ys b)) i) =
        prev (ids (lane xs ys b)) i := by split <;> first | rfl | subst i;rfl
    rw [eq] at rd
    have fr := scalar_away c (z:=((lane xs ys b)[i].point.tag.code : ℝ)) rfl ready
    exact ⟨s,e,(doubly_away fr).trans c,link_row (x:=scanned xs ys out) simple rd⟩
  intro i hi
  obtain ⟨r,lk,_,_,code⟩ := a.search.pointRow hi
  exact (doubly_away (scalar_away lk code ready)).trans (a.search.nodeRow i hi)

theorem lanes {s : Store R_core 10} (a : Pair d I f s xs ys) (hull_ : Hull I xs ys out) :
    ∀ b, Lane (scanned xs ys out) (doubly s.heap out) b := by
  obtain ⟨_,l,r⟩ := a.lanes
  have ready (v : Loc) (m : v ∈ out) : Ready s.heap v :=
    (List.mem_append.mp (hull_.subset m)).elim (l.stream.ready v) (r.stream.ready v)
  intro b
  cases b
  · exact lane_ready l rfl hull_.simple ready
  exact lane_ready r rfl hull_.simple ready

end DCH.Unified.Merger.DisjointCoreCreate
