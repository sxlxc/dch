module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenFormat
import Mathlib.Tactic

/-! Join two nonempty archive or spine lists by writing only the two meeting headers. -/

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

theorem sides {as bs : List SiteData} (eq : xs ++ ys = as ++ z::bs) :
    (∃ rem, xs = as ++ z::rem ∧ bs = rem ++ ys) ∨
    (∃ rem, ys = rem ++ z::bs ∧ as = xs ++ rem) := by
  rcases List.append_eq_append_iff.mp eq with ⟨t,a,b⟩|⟨t,a,b⟩
  · exact .inr ⟨t,b,a⟩
  cases t with
  | nil => exact .inr ⟨[],b.symm,by simpa using a.symm⟩
  | cons w t =>
    obtain ⟨eq,more⟩ := List.cons.inj b
    subst w
    exact .inl ⟨t,a,more⟩

theorem begin_more (zs : List SiteData) (z : SiteData) (ys : List SiteData) :
    beginAt ((z::zs) ++ ys) = .ptr z.addr := rfl

theorem end_more (zs : List SiteData) (z : SiteData) (ys : List SiteData) :
    endAt (zs ++ z::ys) = endAt (z::ys) := by
  rw [←begin_rev,←begin_rev (z::ys),List.reverse_append]
  cases e : (z::ys).reverse with
  | nil => simp at e
  | cons w ws => rfl

def setBoth (h : Heap) (i j : Fin 10) (x y : SiteData) (a b : Row) :=
  (h.insert x.addr (Function.update a j (.ptr y.addr))).insert y.addr (Function.update b i (.ptr x.addr))

variable {x : SiteData} {a b : Row}

theorem Chain.join (l : Chain h i j (xs ++ [x])) (r : Chain h i j (y::ys))
    (ne : i ≠ j) (rd : h.lookup x.addr = some a) (lk : h.lookup y.addr = some b)

    (nd : (((xs ++ [x]) ++ y::ys).map SiteData.addr).Nodup) :
    Chain (setBoth h i j x y a b) i j ((xs ++ [x]) ++ y::ys) := by
  rw [List.map_append] at nd
  obtain ⟨dl,dr,off⟩ := List.nodup_append.mp nd
  intro as z bs split
  rcases sides split with ⟨cs,eq,rfl⟩|⟨cs,eq,rfl⟩
  · obtain ⟨v,hv,pre,post⟩ := l _ _ _ eq
    have away : z.addr ≠ y.addr :=
      off _ (List.mem_map.mpr ⟨_,by rw [eq];simp,rfl⟩) _ List.mem_cons_self
    unfold setBoth
    rw [Finmap.lookup_insert_of_ne _ away]
    cases cs with
    | nil =>
      obtain ⟨same,eq'⟩ := List.append_inj eq (by simpa using (congrArg List.length eq))
      obtain rfl : x = z := (List.cons.inj eq').1
      have hv' := Option.some.inj (hv.symm.trans rd)
      subst v
      exact ⟨_,Finmap.lookup_insert _,(Function.update_of_ne ne _ _).trans pre,
        Function.update_self ..⟩
    | cons w cs =>
      have hz : z.addr ≠ x.addr := by
        rw [eq,List.map_append] at dl
        have dist := (List.nodup_cons.mp (List.nodup_append.mp dl).2.1).1
        intro h
        apply dist
        have last : (w::cs).getLast? = some x := by
          have hx := congrArg List.getLast? eq
          simpa [List.getLast?_append,List.getLast?_cons] using hx.symm
        exact List.mem_map.mpr ⟨x,List.mem_of_getLast? last,h.symm⟩

      rw [Finmap.lookup_insert_of_ne _ hz]
      exact ⟨_,hv,pre,post⟩
  obtain ⟨v,hv,pre,post⟩ := r _ _ _ eq
  have away : z.addr ≠ x.addr :=
    (off _ (List.mem_map.mpr ⟨x,by simp,rfl⟩) _
      (List.mem_map.mpr ⟨_,by rw [eq];simp,rfl⟩)).symm
  unfold setBoth
  cases cs with
  | nil =>
    obtain rfl : y = z := (List.cons.inj eq).1
    have hv' := Option.some.inj (hv.symm.trans lk)
    subst v
    rw [List.append_nil,end_cons]
    exact ⟨_,Finmap.lookup_insert _,Function.update_self ..,
      (Function.update_of_ne ne.symm _ _).trans post⟩
  | cons w cs =>
    have hz : z.addr ≠ y.addr := by
      have tail := (List.cons.inj eq).2
      rw [tail] at dr
      exact fun h => (List.nodup_cons.mp dr).1
        (List.mem_map.mpr ⟨_,by simp,h⟩)
    rw [Finmap.lookup_insert_of_ne _ hz,Finmap.lookup_insert_of_ne _ away,end_more]
    exact ⟨_,hv,pre,post⟩

end WingChain
end DCH.Unified.Merger.PhysMergerFinal.Finish
