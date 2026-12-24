module
public import DCH.Unified.Merger.DisjointCoreCreate.Hull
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
open SymbolicCreate (HeapSub)
variable {d : Directory} {b : Bool} {h k : Heap} {xs : List Loc} {w : Word}

def RowsAt (d : Directory) (b installed : Bool) (h : Heap) : Word → List Loc → Prop
  | _, [] => True
  | p, v::vs => v.side = b ∧ v.base = baseOf d v.point ∧
    v.incident = none ∧ v.shortcut = none ∧ h.lookup v.cache = some (cacheRow v) ∧
    h.lookup v.addr = some (if installed then locRow v p (first vs) .nil .nil
      else blank v p (first vs)) ∧ RowsAt d b installed h (.ptr v.addr) vs

theorem rows_back (a : Back d b h w xs) (inc : HeapSub h k) (ys : List Loc)
    (head : w = first ys) (tail : RowsAt d b false k (first xs) ys) :
    RowsAt d b false k .nil (xs.reverse ++ ys) := by
  induction a generalizing ys with
  | nil => exact tail
  | @add h w v vs _ fr fresh side base clean ih =>
    have ne : v.cache ≠ v.addr := fun e => fresh (Finmap.mem_insert.mpr (.inl e.symm))
    have sub : HeapSub h k := by
      intro i r lk
      have m := Finmap.mem_of_lookup_eq_some lk
      have e : i ≠ v.addr := fun e => fresh (Finmap.mem_insert.mpr (.inr (e ▸ m)))
      have n : i ≠ v.cache := fun e => fr (e ▸ m)
      exact inc _ _ ((Finmap.lookup_insert_of_ne _ e).trans ((Finmap.lookup_insert_of_ne _ n).trans lk))
    rw [List.reverse_cons,List.append_assoc,List.singleton_append]
    refine ih sub (v::ys) rfl ⟨side,base,clean.1,clean.2,inc _ _
      ((Finmap.lookup_insert_of_ne _ ne).trans (Finmap.lookup_insert _)),?_,tail⟩
    rw [← head];exact inc _ _ (Finmap.lookup_insert _)

theorem stream_of_rows {i : Bool} (a : RowsAt d b i h w xs) (inc : HeapSub h k) :
    Stream k xs := by
  induction xs generalizing w with
  | nil => trivial
  | cons v vs ih =>
    obtain ⟨_,_,_,_,lk,rd,tail⟩ := a
    cases i <;> exact ⟨⟨⟨_,inc _ _ rd,rfl,rfl⟩,inc _ _ lk⟩,⟨_,inc _ _ rd,rfl⟩,ih tail⟩

theorem rows_nodes {ads : List ℕ} (a : RowsAt d b false h w xs)
    (updates : List.Forall₂ (fun i j => ∃ r, h.lookup i = some r ∧
      k.lookup i = some (Function.update r 5 (.ptr j))) (ids xs) ads)
    (keep : ∀ v ∈ xs, k.lookup v.cache = h.lookup v.cache) :
    ∃ ys, RowsAt d b true k w ys ∧ ids ys = ids xs ∧
      ys.map Loc.point = xs.map Loc.point ∧ ys.map Loc.node = ads ∧ ys.map Loc.cache = xs.map Loc.cache := by
  induction xs generalizing w ads with
  | nil =>
    cases updates
    exact ⟨[],trivial,rfl,rfl,rfl,rfl⟩
  | cons v vs ih =>
    obtain ⟨side,base,ci,cs,lk,rd,tail⟩ := a
    cases updates with
    | @cons _ j _ js pair rest =>
      obtain ⟨u,old,new⟩ := pair
      obtain rfl := Option.some.inj (old.symm.trans rd)
      obtain ⟨ys,rows,eq,pts,nodes,caches⟩ := ih tail rest (fun _ m => keep _ (.tail _ m))
      let x := {v with node := j}
      have e : first ys = first vs := congrArg front eq
      have same : Function.update (blank v w (first vs)) 5 (.ptr j) =
          locRow x w (first ys) .nil .nil := by
        rw [e];unfold x locRow; simp only [ci,cs]
        funext f;fin_cases f <;> rfl
      refine ⟨x::ys,⟨side,base,ci,cs,(keep v List.mem_cons_self).trans lk,?_,rows⟩,
        congrArg (List.cons v.addr) eq,congrArg (List.cons v.point) pts,
        congrArg (List.cons j) nodes,congrArg (List.cons v.cache) caches⟩
      exact new.trans (congrArg some same)

theorem installed {f z : Heap} {ads : List ℕ} (back : Back d b h .nil xs.reverse)
    (ed : Relink.Installed (h ∪ f) (z ∪ f) (ids xs) ads) :
    ∃ ys, RowsAt d b true (z ∪ f) .nil ys ∧ ids ys = ids xs ∧
      ys.map Loc.point = xs.map Loc.point ∧ ys.map Loc.node = ads ∧ ys.map Loc.cache = xs.map Loc.cache := by
  have raw := rows_back back (k:=h ∪ f) (fun _ _ => TieBookWrapper.leftRead) [] rfl trivial
  rw [List.reverse_reverse,List.append_nil] at raw
  have st := stream_of_rows raw (k:=h ∪ f) (fun _ _ => id)
  exact rows_nodes raw ed.2.2 (fun v m => ed.2.1 _ ((st.ready v m).cache_out st.ready))

end DCH.Unified.Merger.DisjointCoreCreate
