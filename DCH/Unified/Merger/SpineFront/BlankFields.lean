module
public import DCH.Unified.Merger.SpineFront.EditPaths
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineFront
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow PerturbCmp Filter SpineCore
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open scoped Classical

namespace Crossing
open ArchivePath
abbrev Masked := ℕ → Fin 10 → Prop

structure Blanked (h g : Heap) (mask : Masked) : Prop where
  keys : g.keys = h.keys
  read : ∀ i row, h.lookup i = some row → ∃ q, g.lookup i = some q ∧
    ∀ j, q j = if mask i j then .nil else row j

variable {h g k : Heap} {mask next : Masked} {i : ℕ} {j : Fin 10}

theorem Blanked.trans (a : Blanked h g mask) (b : Blanked g k next) :
    Blanked h k (fun i j => mask i j ∨ next i j) := by
  refine ⟨b.keys.trans a.keys,fun i row rd => ?_⟩
  obtain ⟨_,lk,e⟩ := a.read i row rd
  obtain ⟨_,out,u⟩ := b.read i _ lk
  refine ⟨_,out,fun j => ?_⟩
  rw [u,e]
  split_ifs <;> first | rfl | tauto

theorem Blanked.refl (h : Heap) (off : ∀ i j, ¬mask i j) : Blanked h h mask :=
  ⟨rfl,fun _ _ lk => ⟨_,lk,fun _ => (ite_eq_right (off _ _)).symm⟩⟩

theorem Blanked.mono (a : Blanked h g mask) (eq : ∀ i j, mask i j ↔ next i j) :
    Blanked h g next := by
  rwa [show next = mask from funext fun i => funext fun j => propext (eq i j).symm]

theorem Blanked.write (h : Heap) (i : ℕ) (j : Fin 10) :
    Blanked h (updField h (some i) j .nil) (fun u k => i = u ∧ k = j) := by
  refine ⟨updField_keys ..,fun u q rd => ?_⟩
  obtain ⟨_,lk,fields⟩ := read_update rd (some i) j .nil
  exact ⟨_,lk,by simp [fields]⟩

theorem Blanked.same (a : Blanked h g mask) (off : ∀ j, ¬mask i j) :
    g.lookup i = h.lookup i := by
  cases e : h.lookup i with
  | none =>
    rw [Finmap.lookup_eq_none,←Finmap.mem_keys,a.keys,Finmap.mem_keys]
    exact Finmap.lookup_eq_none.mp e
  | some q =>
    obtain ⟨_,lk,fields⟩ := a.read _ _ e
    rw [lk];exact congrArg some (funext fun j => (fields j).trans (ite_eq_right (off j)))

structure Job where
  slot : Port
  col : Fin 4
  jump : Bool

def jobs (js : List Port) : List Job := js.flatMap fun p =>
  [⟨p,0,false⟩,⟨p,1,false⟩,⟨p,2,false⟩,⟨p,3,false⟩,⟨p,2,true⟩,⟨p,3,true⟩]

def Job.vertex (d : Job) (o : OwnerRec) : Loc := ![o.left,o.right,o.leftSrc,o.rightSrc] d.col
def Job.field (d : Job) : Fin 10 :=
  if d.jump then (if d.col = 2 then 5 else 6) else Fin.castAdd 6 d.col
def Job.dest (d : Job) (tab : IncidentTable) (v : Loc) :=
  if d.jump then v.node else (tab v).addr

def effect (x : Data) (p : Loc) (flip : Bool) (tab : IncidentTable)
    (ws : Port → Word) (d : Job) : Masked := fun i j =>
  ∃ z ∈ x.both, ws d.slot = .ptr z.addr ∧ ∃ o ∈ z.owner,
    (flip = true ∨ (d.vertex o).node ≠ p.node) ∧ d.dest tab (d.vertex o) = i ∧ j = d.field

def effects (x : Data) (p : Loc) (flip : Bool) (tab : IncidentTable)
    (ws : Port → Word) (ds : List Job) : Masked := fun i j => ∃ d ∈ ds, effect x p flip tab ws d i j

end Crossing

end DCH.Unified.Merger.SpineFront
