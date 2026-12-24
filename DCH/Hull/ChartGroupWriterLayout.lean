module

public import DCH.Hull.ChartGroupWriterArcs
import Mathlib.Tactic

/-! Recover exact functional chunk widths by testing the remaining number of points against twice the rank budget. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Group.Writer
open PointerMachine HeapFrame Parametric Kinetic IntervalTree
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Slot.Primary (Reg Work Program)
open BucketMemory.Native.Historical (Preserves SideAt)
open Sentinels.Symbolic.RecordKeys (Row Key)
open Buckets (Config PairAt)
open scoped Classical

open Buckets.PairPage (mask mask_keep)
variable {A : Finset ℕ}
variable {m k frame z : Rows 6} {s t u : Work} {d : JoinDelete.Physical.Directory}
  {H : Rows 9} {mate : ℕ → ℕ} {i j a b : ℕ} {v : Fin 6 → Word} {c : Config} {fb : Row}
  {p r : Point} {ps xs ys : List Point} {w w' : Word} {ids : List ℕ} {xs' : List ℕ}

def Sized (h : ℕ) : List (List Point) → Prop
  | [] | [_] => True
  | x::y::xs => x.length=h ∧ Sized h (y::xs)

theorem sized_append (h : ℕ) (cs : List (List Point)) (last : List Point)
    (bound : ∀x∈cs,x.length=h) : Sized h (cs++[last]) := by
  induction cs with
  | nil => trivial
  | cons c cs ih =>
    have eq := bound c (.head _)
    have tail := ih (fun _ hit => bound _ (.tail _ hit))
    cases cs <;> exact ⟨eq,tail⟩

theorem layout (h : ℕ) (pos : 0<h) (ps : List Point) : Sized h (packList h ps) := by
  have loop (s : Chunks Point) (ok : s.Valid h) (xs : List Point) :
      (xs.foldl (Chunks.push h) s).Valid h := by
    induction xs generalizing s with
    | nil => exact ok
    | cons x xs ih => exact ih _ (Chunks.push_valid h pos s ok x).1
  let s := ps.foldl (Chunks.push h) Chunks.empty
  obtain ⟨_,_,sizes,low⟩ : s.Valid h :=
    loop Chunks.empty (by simp [Chunks.Valid,Chunks.empty];omega) ps
  change Sized h s.finish
  unfold Chunks.finish
  split
  · rename_i zero
    have none : s.doneRev=[] := by by_contra ne;have := low ne;omega
    rw [none,List.reverse_nil];trivial
  · exact sized_append h _ _ (fun _ m => sizes _ (List.mem_reverse.mp m))

def width (h n : ℕ) := if n<2*h then n else h

structure Layout (h : ℕ) (cs : List (List Point)) : Prop where
  valid : WellPacked h cs
  size : Sized h cs

theorem Layout.pop {h : ℕ} {cs : List (List Point)} (q : Layout h (xs::cs)) :
    0<xs.length ∧ width h (xs++cs.flatten).length=xs.length ∧ Layout h cs := by
  obtain ⟨nz,hi,_⟩ := q.valid _ (.head _)
  cases cs with
  | nil =>
    refine ⟨nz,?_,by exact ⟨(fun _ m => nomatch m),trivial⟩⟩
    simp [width,hi]
  | cons y cs =>
    obtain ⟨len,rest⟩ := q.size
    have other := (q.valid y (.tail _ (.head _))).2.2.resolve_right (by simp)
    refine ⟨nz,?_,⟨?_,rest⟩⟩
    · simp only [width,List.length_append,List.flatten_cons,len]
      split <;> omega
    · intro x hx
      obtain ⟨a,b,lo⟩ := q.valid x (.tail _ hx)
      exact ⟨a,b,.inl (lo.resolve_right (by simp))⟩

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Group.Writer
