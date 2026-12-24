module

public import DCH.Hull.ChartBucketRisePatchTerminal
import Mathlib.Tactic

/-! The in-place singleton branch of the symbolic Store.repair cost model.
Lift the loop to real six-field rows. The other two fields, including
allocator links on temporary stack records, survive exactly. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat.Rise.ChildEdit.Ancestor.Patch
open PointerMachine HeapFrame IntervalTree Parametric Kinetic
open Sentinels.Symbolic.RecordKeys (Page Item Key)
open Sentinels.Symbolic.RecordKeys
local notation "ρ" => BTree.Addressed.DirectoryMachine.row
open Merger.Physical.BridgeCode (Script Atom ops assign)
open PageEditMachine (Kept Ref keyRow descRow)
open QueryPageMachine (separator endpoint midpoint)
open PageKeyMachine (KeyAt CutAt)
open scoped Classical

variable {α : Type} {addr slot : α→ℕ} {fb : Row} {tag : Point→ℕ}
    {l r : Page α} {h k : Rows 4} {i j d n hd a b x y z u v w : ℕ}


variable {p q lo hi lv rv : ℕ} {s t : Mem}
variable {A B : Finset ℕ} {left_ : Bool} {ptr tail : Word}
open PairPage (mask mask_keep mask_lookup mask_keys)

variable {root : ℕ} {fs : List (Page.Frame α)} {f : Page.Frame α}
open HierarchySeekMachine (flagWord)
open Merger.Physical.BridgeCode (set)

variable {e : Item α}

def close := Routine.seq 0 (seed.code 0) unwind

theorem close_stable : RecordFields.Stable close := (RecordFields.script_stable _ _).seq stable _

theorem Effect.kept (eff : Effect h k A) : Kept (mask h A) k := by
  intro i row rd
  rw [mask_lookup] at rd
  split at rd
  · contradiction
  rename_i off
  rw [eff.frame _ off];exact rd

theorem Effect.next {m : Rows 4} (first : Effect h k A) (second : Effect k m B) :
    Effect h m (A∪B) := by
  refine ⟨second.shape.trans first.shape,?_⟩
  intro i hi
  simp only [Finset.mem_union,not_or] at hi
  exact (second.frame _ hi.2).trans (first.frame _ hi.1)

theorem close_runs (s : Mem)
    (edge : Terminal addr slot fb tag s.heap n A e)
    (path : Trail addr slot fb tag (mask s.heap {n}) n ptr fs A root)
    (page : s.reg 28=.ptr (addr e.data)) (node : s.reg 27=.ptr n)
    (stack : s.reg 21=ptr) (nil_ : s.reg 22=.nil) :
    ∃t,close.Runs s t (140*fs.length+24) s.size ∧
      Done addr slot fb tag s t (Page.close fs (.tip e)).ret root ({n}∪A) := by
  obtain ⟨u,lo,hi,exec,eff,data,low,high,pass⟩ := seed_exec s edge page node
  have input : Input u lo hi ptr :=
    ⟨low,high,(pass 21 (by decide)).trans stack,(pass 22 (by decide)).trans nil_⟩
  obtain ⟨t,go,eff',out,reg⟩ := unwind_runs u (path.mono eff.kept) data input
  have start := seed.sound 0 exec
  have cost := Routine.seq_runs 0 start.1 go
  refine ⟨t,cost.mono ?_ (max_le le_rfl start.2.le),eff.next eff',out,
    fun j hj => (reg j hj).trans (pass _ (by omega))⟩
  change 18+1+(140*fs.length+4)≤_
  omega

abbrev Wide := PointerMachine.Store 32 6
def program := RecordFields.routine close 2
def lower (s : Wide) : Mem := ⟨s.reg,Arena.project s.heap⟩

structure Mutation (h k : Rows 6) (A : Finset ℕ) : Prop where
  shape : k.keys=h.keys
  metadata : Arena.metadata (F:=4) k=Arena.metadata h
  outside : ∀i,i∉A → k.lookup i=h.lookup i

theorem lift {h : Rows 6} (effect : Effect (Arena.project h) k A) :
    Mutation h (RecordFields.heap (Arena.metadata (F:=4) h) k) A := by
  refine ⟨by rw [RecordFields.keys,effect.shape,Arena.project_keys],?_,?_⟩
  · funext i
    by_cases hit : i∈k.keys
    · exact Arena.metadata_heap hit
    have off := hit
    rw [effect.shape,Arena.project_keys] at off
    have k₀ := Finmap.lookup_eq_none.mpr (show i∉k from hit)
    have h₀ := Finmap.lookup_eq_none.mpr (show i∉h from off)
    simp [Arena.metadata,RecordFields.lookup,k₀,h₀]
  · intro i hi
    have eq := congrArg (Finmap.lookup i) (Arena.heap_project (F:=4) h)
    rw [RecordFields.lookup] at eq
    rw [RecordFields.lookup,effect.frame _ hi]
    exact eq

theorem program_runs (s : Wide)
    (edge : Terminal addr slot fb tag (Arena.project s.heap) n A e)
    (path : Trail addr slot fb tag (mask (Arena.project s.heap) {n}) n ptr fs A root)
    (page : s.reg 28=.ptr (addr e.data)) (node : s.reg 27=.ptr n)
    (stack : s.reg 21=ptr) (nil_ : s.reg 22=.nil) :
    ∃t,program.Runs s t (140*fs.length+24) s.size ∧
      Mutation s.heap t.heap ({n}∪A) ∧
      Done addr slot fb tag (lower s) (lower t) (Page.close fs (.tip e)).ret root ({n}∪A) := by
  obtain ⟨u,go,eff,out,regs⟩ := close_runs (lower s) edge path page node stack nil_
  let t := RecordFields.store (Arena.metadata (F:=4) s.heap) u
  have call := close_stable.runs (Arena.metadata (F:=4) s.heap) go
  have start : RecordFields.store (Arena.metadata (F:=4) s.heap) (lower s)=s :=
    congrArg (PointerMachine.Store.mk s.reg) (Arena.heap_project _)
  have back : lower t=u := congrArg (PointerMachine.Store.mk u.reg) (Arena.project_heap _ _)
  have size : (lower s).size=s.size := congrArg Finset.card (Arena.project_keys _)
  rw [start,size] at call
  refine ⟨t,call,lift eff,?_⟩
  rw [back]
  exact ⟨eff,out,regs⟩

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat.Rise.ChildEdit.Ancestor.Patch
