module

public import DCH.Hull.ChartGroupWriterSeal
import Mathlib.Tactic

/-! The entire bulk publication, with one shared endpoint per adjacent pair and one header per actual chunk. -/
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

open Sentinels.Symbolic (Leaf Arc Report edge upper lower)
open Buckets.Packet (ArcStack)
variable {prev : Option Point} {n : ℕ} {arcs : List Sentinels.Symbolic.Arc}


variable {h : ℕ} {cs : List (List Point)} {rs : List Sentinels.Symbolic.Report}


theorem first_point (valid : Layout h cs) :
    ((cs.head?.bind List.head?).or none)=cs.flatten.head? := by
  cases cs with
  | nil => rfl
  | cons xs cs =>
    obtain ⟨p,ys,rfl⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos valid.pop.1)
    rfl

theorem describe_cons (prev : Option Point) (p : Point) (xs : List Point) (valid : Layout h cs) :
    (Sentinels.Symbolic.describe prev none ((p::xs)::cs)).ret =
      groupReport prev p xs cs.flatten ::
        (Sentinels.Symbolic.describe (afterPoint prev (p::xs)) none cs).ret := by
  rw [Sentinels.Symbolic.describe]
  dsimp only
  unfold groupReport
  rw [first_point valid,divider_last,after_getLast]

theorem chunks_runs (cs : List (List Point)) (valid : Layout h cs) (lt : Increasing cs.flatten)
    (s : Machine) (room : Buffer A s.base m frame)
    (entry : Listing A c m fb prev cs.flatten rs h s) :
    let new_ := (Sentinels.Symbolic.describe prev none cs).ret
    ∃t k,chunks.Runs s t (152*cs.flatten.length+1) (s.size+4*cs.flatten.length) ∧
      Buffer A t.base k frame ∧ Preserves m k ∧
      Buckets.Stream.Input c (mask k A) fb c.tag (t.reg 16) (new_.reverse++rs) := by
  induction cs generalizing prev m s rs with
  | nil =>
    have stop : active.target s=some false := by rw [entry.test];rfl
    exact ⟨s,m,Routine.while_done stop,room,fun _ _ hit => hit,entry.data⟩
  | cons xs cs ih =>
    obtain ⟨nz,len,rest⟩ := valid.pop
    obtain ⟨p,xs,rfl⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos nz)
    have yes : active.target s=some true := by rw [entry.test];simp
    rw [List.flatten_cons] at entry lt
    obtain ⟨u,y,run,mid,ext,tail⟩ := issueChunk_runs s room entry len lt
    obtain ⟨t,k,loop,out,more,new_⟩ := ih rest (List.pairwise_append.mp lt).2.1 u mid tail
    have full := Routine.while_step (reg:=0) yes run loop
    have := run.output_size
    dsimp only
    rw [describe_cons _ _ _ rest,List.reverse_cons,List.append_assoc,List.singleton_append,
      List.flatten_cons,List.length_append]
    exact ⟨_,_,full.mono (by omega) (by omega),out,preserve ext more,new_⟩

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Group.Writer
