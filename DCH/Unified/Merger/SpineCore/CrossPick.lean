module
public import DCH.Unified.Merger.SpineCore.CrossMatch
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineCore.Init
open PointerMachine DCH.Merger DCH.Unified.JoinDelete HeapFrame
open DisjointCore PerturbCmp Filter DisjointCoreWindow
open TieBookWrapper (Heap Row Split Name volume Mem Micro Code)
open FingerTree24Mut (Step)
open scoped Classical

namespace Cross
open Overlay Historical Seeding Axis DisjointCoreFront
open Set
variable {S T : Finset Point} {G K : Finset Shortcut} {τ : Params} {A I : Inputs}
  {x : Data} {g base h f : Heap} {r : ℕ} {tab : IncidentTable}
  {d : Bool} {c : Columns} {z : SiteData} {o : OwnerRec}

def pick (tab : IncidentTable) (high : Bool) (i : ℕ) (a : Word) (zs : List SiteData) :=
  zs.foldl (fun prev z => if target tab high z = some i then .ptr z.addr else prev) a

variable {zs : List SiteData} {l h' : ℝ} {i : ℕ} {high : Bool} {a : Word}

theorem pick_none (off : ∀ z ∈ zs, target tab high z ≠ some i) :
    pick tab high i a zs = a := by
  induction zs with
  | nil => rfl
  | cons z zs ih =>
    rw [pick,List.foldl_cons,ite_eq_right (off z List.mem_cons_self)]
    exact ih (fun _ m => off _ (.tail _ m))

theorem pick_left (tiles : Tiles c l h' zs)
    (hit : ∀ z ∈ zs, target tab true z = some i ↔ c.hi z = h') :
    pick tab true i .nil zs = optPtr (zs.getLast?.map SiteData.addr) := by
  induction tiles with
  | nil => rfl
  | @cons a b z us lo lt tail ih =>
    cases us with
    | nil =>
      have eq : ∀ {u v}, Tiles c u v [] → u = v := by intro u v t;cases t;rfl
      simp [pick,(hit z List.mem_cons_self).mpr (eq tail),optPtr]
    | cons u us =>
      have range := tail.range.2 u List.mem_cons_self
      have ne := (range.1.trans_lt (range.2.1.trans_le range.2.2)).ne
      rw [pick,List.foldl_cons,ite_eq_right (mt (hit z List.mem_cons_self).mp ne)]
      simpa [pick] using ih (fun _ m => hit _ (.tail _ m))

theorem pick_right (tiles : Tiles c l h' zs)
    (hit : ∀ z ∈ zs, target tab false z = some i ↔ c.lo z = l) :
    pick tab false i .nil zs = optPtr (zs.head?.map SiteData.addr) := by
  cases tiles with
  | nil => rfl
  | @cons a b z us lo lt tail =>
    rw [pick,List.foldl_cons,ite_eq_left ((hit z List.mem_cons_self).mpr lo)]
    exact pick_none (a:=.ptr z.addr) (zs:=us) fun y m => mt (hit y (.tail z m)).mp
      (lt.trans_le (tail.range.2 y m).1).ne'

theorem picks {pre post : List SiteData} {p : ℝ}
    (left : Tiles c l p pre) (right : Tiles c p h' post)
    (before : ∀ z ∈ pre ++ post, target tab true z = some i ↔ c.hi z = p)
    (after : ∀ z ∈ pre ++ post, target tab false z = some i ↔ c.lo z = p) :
    pick tab true i .nil (pre ++ post) = optPtr (pre.getLast?.map SiteData.addr) ∧
    pick tab false i .nil (pre ++ post) = optPtr (post.head?.map SiteData.addr) := by
  have b : ∀ z ∈ post, target tab true z ≠ some i := by
    intro z m
    have u := right.range.2 z m
    exact mt (before _ (List.mem_append_right _ m)).mp (u.1.trans_lt u.2.1).ne'
  have a : ∀ z ∈ pre, target tab false z ≠ some i := by
    intro z m
    have u := left.range.2 z m
    exact mt (after _ (List.mem_append_left _ m)).mp (u.2.1.trans_le u.2.2).ne
  simp only [pick,List.foldl_append]
  change pick tab true i (pick tab true i .nil pre) post = _ ∧
    pick tab false i (pick tab false i .nil pre) post = _
  rw [pick_none b,pick_none a]
  exact ⟨pick_left left (fun _ m => before _ (List.mem_append_left _ m)),
    pick_right right (fun _ m => after _ (List.mem_append_right _ m))⟩

end Cross

end DCH.Unified.Merger.SpineCore.Init
