module

public import DCH.Hull.ChartBucketRisePatchPlateCommit
import Mathlib.Tactic

/-! Track the historical page through the ordinary arena update. The same certificate supports an empty page install and a nonempty parent repack. -/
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


open PageSeekMachine (kept_keys)
open NavigationBuildMachine (wrapRow emit states emit_runs)
open PairPage (identical)
variable {base : Rows 4} {A B : Finset ℕ} {p : Ports}
    {src dst : Item α→Ports→ℕ→Prop} {st : Sentinels.Symbolic.RecordKeys.Store α}
    {side lo hi : ℕ}

open NavigationBuildMachine (Bounds)
open PageCollectMachine (items)
open BTree.Addressed.DirectoryMachine (Stored)
open NavigationTraversal (Canonical)
open QueryPageMachine (directory)
variable {root : ℕ}

variable {xs : List ℕ}

open NavigationRenewal (Source sourceRows)
open NavigationRetirement (Owned Foreign)
open HierarchySeekMachine (Held)
variable {image : Incremental.ResidentBase.Image} {reg : ℕ} {beforeHeap afterHeap : Rows 6}

open NavigationCommit (core ParentTip)
open NavigationSpliceRepack (localKept hide)

open NavigationRepack (Resident)
open PagePackMachine (Forest)
variable {fallback : Item α} {es : List (Item α)} {arity : ℕ} {head : Word} {ord : List ℕ}

theorem plate_repack (s : NavigationRepack.Mem)
    (resident : Resident s.heap reg d a image n ord xs)
    (first : s.reg 17=head) (present : es≠[])
    (dest : s.reg 45=.ptr reg) (count : s.reg 40=.scalar (arity:ℝ))
    (tip : Ref addr (core (Arena.clearedRows s.heap ord) reg d a xs) (.tip fallback) i)
    (stream : Forest addr (core (Arena.clearedRows s.heap ord) reg d a xs) head (es.map Page.tip))
    (bounds : ∀e∈es,Bounds addr slot fb tag base e)
    (keep : Kept base (core (Arena.clearedRows s.heap ord) reg d a xs))
    {after time peak} (call : NavigationRepack.program.Runs s after time peak) :
    Encased addr slot fb tag base after.heap a
      (Sentinels.Symbolic.RecordKeys.Store.pack fallback es arity).ret := by
  let h₀ := Arena.clearedRows s.heap ord
  let store := (Sentinels.Symbolic.RecordKeys.Store.pack fallback es arity).ret
  obtain ⟨page,pageRead,descPort⟩ := resident.tip.field
  obtain ⟨descriptor,term,dRead,branch,empty,termRead⟩ := resident.tip.descriptor
  obtain ⟨_,hRead,_⟩ := resident.base.header
  have dLive : d∈h₀.keys := Finmap.mem_of_lookup_eq_some dRead
  have rLive : reg∈h₀.keys := Finmap.mem_of_lookup_eq_some pageRead
  have aLive : a∈h₀.keys := Finmap.mem_of_lookup_eq_some hRead
  have navLive {j} (hit : j∈xs) : j∈h₀.keys := resident.nav.managed.live (List.mem_toFinset.mpr hit)
  have live : (reg::d::a::xs).toFinset⊆h₀.keys := by
    intro j hit;simp only [List.mem_toFinset,List.mem_cons] at hit
    rcases hit with rfl|rfl|rfl|mem
    · exact rLive
    · exact dLive
    · exact aLive
    · exact navLive mem
  obtain ⟨t,os,_,pack,ptr,dest',count',numeric,_,_,_,_,frame,desc,restore⟩ :=
    NavigationPageArena.renew_runs addr s fallback es arity reg d a xs ord resident.receipt (alive dLive).2
      ⟨page,localKept _ _ _ _ pageRead,descPort⟩ dest live tip stream first (fun bad => (present bad).elim)
  have whole : Kept (Arena.project h₀) (Arena.project t.heap) := by
    intro j row rd;unfold h₀ at rd;rw [←restore] at rd;exact localKept _ _ _ _ rd
  have grow : Kept (core h₀ reg d a xs) (core t.heap reg d a xs) := by
    rw [NavigationPageArena.flat,NavigationPageArena.flat];exact NavigationSpliceRepack.hide whole _
  have stay (j) (ne : j≠d) (mem : j∈h₀.keys) : t.heap.lookup j=h₀.lookup j := by
    obtain ⟨row,hit⟩ := Finmap.mem_iff.mp mem
    exact (frame j row ne hit).trans hit.symm
  have sec := NavigationRetirement.base_move resident.base (stay _ resident.tip.distinct.symm rLive)
    (stay _ resident.tip.external.1.symm aLive)
    (fun j mem => stay j (fun eq => resident.tip.external.2.2 (eq ▸ mem)) (resident.base.state.live mem))
  have old := resident.nav.move (stay _ resident.tip.external.1.symm aLive)
    (fun j mem => stay _ (fun eq => resident.tip.external.2.1 (eq ▸ mem)) (navLive mem))
  obtain ⟨_,rd,fields,_⟩ := desc descriptor dRead
  have ttip : ParentTip t.heap reg d a xs image :=
    ⟨⟨_,(stay _ resident.tip.distinct.symm rLive).trans pageRead,descPort⟩,
      ⟨_,term,rd,(congrFun fields 2).trans branch,(congrFun fields 3).trans empty,grow _ _ termRead⟩,
      resident.tip.distinct,resident.tip.external⟩
  have through : Kept base (core t.heap reg d a xs) := fun j row hit => grow _ _ (keep j row hit)
  have entries (e) (mem : e∈PageCollectMachine.items store.dir) : Bounds addr slot fb tag base e := by
    apply bounds
    unfold store at mem
    rwa [NavigationCanonical.pack_items,ite_eq_right present] at mem
  have canonical : Canonical store.dir := NavigationCanonical.pack ..
  obtain ⟨u,_,_,_,_,_,go,_⟩ := NavigationCommit.commit_runs addr slot id id t reg store xs sec old
    resident.external dest' ptr (count'.trans count) ttip numeric canonical
      (fun e he => (entries e he).mono through)
  rw [PairPage.identical call (Routine.seq_runs 0 pack go)]
  exact plate_commit t sec old resident.external dest' ptr (count'.trans count) ttip numeric canonical entries through go

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat.Rise.ChildEdit.Ancestor.Patch
