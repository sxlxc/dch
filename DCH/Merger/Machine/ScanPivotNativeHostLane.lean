module

public import DCH.Merger.Machine.ScanPivotNativeHostAttach
import Mathlib.Tactic

/-! Extracting the logical interval of a physical thread gives the input contract for the finite loop. The cut performs no scan. -/
@[expose] public section
noncomputable section
namespace DCH.JoinDelete.Physical.ForkPath.Borrowed
open PointerMachine FingerTree.Code FingerTree.Code.Flow Merger Merger.Physical SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation TwoSource
open Merger.Publish (Allocated)
open ExtractorMove (Local)
open scoped Classical

variable {h k : Storage} {c x : Cell} {i : ℕ} {xs ys : List Cell} {m n : Memory}
open SharedHandle.Register
variable {I : Inputs} {dir l r : ℕ} {A B : List Cell} {es : List Item} {D : Physical.Directory}
  {d : Bool} {p : Point} {L : List Point} {s : Local} {a u v : Memory}
  {pre post : List Cell} {old : Cell} {ids : Cell → ℕ} {pkt : List (Point × ℕ)}
  {st : Transition d a m u v n I dir l r A B es pre old post xs ids pkt}
variable {w : Memory}
local notation "pivot" => locate es old.point


namespace Compact
open BridgeCode
variable {loc start : Point → ℕ} {left arc right : List Point} {J : Inputs}
local notation "target_" => (I.replace d p L)
local notation "fresh_" => (I.report target_)
local notation "first_" => (RemovalModel.chain d A B pre xs post false)
local notation "second_" => (RemovalModel.chain d A B pre xs post true)

namespace Zig.Port.Host
open March Trim
open Glide (follow follow_start)
variable {lo hi : Point}
variable {tick : ℕ}
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {j : ℕ} {b : Point} {T W cold_ : List Point} {u v : Point}
variable {name : Point → ℕ} {stop head_ : ℕ}

open PaperReplace PaperReplace.Direct
variable {c : Specialized.Setting} {v₀ : Labelled.Manager c.inner}
  {out : CallResult (Labelled.Manager c.inner)} {ρ : ℕ → ℕ} {key : Point → ℕ}
local notation "src_" => (c.outer.pad I)
local notation "code_" => (c.code.paint ∅ (c.outer.pad I))
local notation "pad_" => (c.inner.pad v₀.core.raw.inputs)
local notation "heap_" => (v₀.core.raw.store.source.heap)
local notation "ref_" => (address c v₀ I)
local notation "link_" => (ρ ∘ address c v₀ I)
local notation "before_" => (c.outer.inner.left)
local notation "after_" => (c.outer.inner.right)

variable {endA endB prev cur : Word}

namespace Zip
variable {f : File}

def shell (h : Storage) (d : Bool) (loc : Point → ℕ) (q : Point) :=
  byField h (SharedHandle.side d) (.ptr (loc q))

theorem lane {first : ℕ}
    (path : SourceSplice.Links h 1 (first::P.map key) endA)
    (cut : P=left++arc++right) :
    let last := nextAt (right.map key) endA
    FingerTree.Code.read h (low key left first) 1=some (nextAt (arc.map key) last) ∧
      SourceSplice.Links h 1 (arc.map key) last := by
  obtain ⟨pre,head_⟩ : ∃pre,first::left.map key=pre++[low key left first] := by
    cases left using List.reverseRecOn with
    | nil => exact ⟨[],rfl⟩
    | append_singleton left q => exact ⟨first::left.map key,by simp [low]⟩
  have split : first::P.map key=(pre++(low key left first::arc.map key))++right.map key := by
    rw [cut,List.map_append,List.map_append]
    simpa only [List.append_assoc,List.cons_append,List.singleton_append,List.nil_append] using
      congrArg (·++(arc.map key++right.map key)) head_
  rw [split] at path
  exact ((links_append ..).mp ((links_append ..).mp path).1).2

theorem located (stage : Staged w J dir l r A B loc seen) {cell : Cell}
    (m : cell∈cells d A B) : shell w.heap d loc cell.point=cell.addr := by
  obtain ⟨_,v⟩ := (stage.refs _ (List.mem_map_of_mem (Retained.side_in m))).1
  have row := v.shell d
  rw [occurrence_side,partner_eq (Clip.ordered stage d) m] at row
  simp [shell,byField,row,ptr]

theorem compact (stage : Staged w J dir l r A B loc seen) (d : Bool) :
    let s := shell w.heap d loc
    SourceSplice.Links w.heap 1 (headers l r d::(J.side d).map s) .nil ∧
      ((J.side d).map s).Nodup ∧
      ∀q∈J.side d,FingerTree.Code.read w.heap (s q) 2=some (.ptr (loc q)) ∧
        s q∈(A++B).map Cell.addr := by
  have source_ : Thread w.heap (headers l r d) (cells d A B) := by
    cases d <;> first | exact stage.roots.leftSource | exact stage.roots.rightSource
  have side_ : (cells d A B).map Cell.point=J.side d := by cases d <;> first | exact stage.left | exact stage.right
  have keys : (J.side d).map (shell w.heap d loc)=(cells d A B).map Cell.addr := by
    rw [←side_,List.map_map]
    exact List.map_congr_left (fun _ h => located stage h)
  refine ⟨keys ▸ source_.forward,keys ▸ (List.nodup_cons.mp source_.unique).2,?_⟩
  intro q hq
  rw [←side_] at hq
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hq
  rw [located stage ha]
  exact ⟨(stage.stable.rows _ (List.mem_map_of_mem (Retained.side_in ha))).1,
    List.mem_map_of_mem (Retained.side_in ha)⟩

end Zip

end Zig.Port.Host

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
