module

public import DCH.Hull.ChartBucketRisePatchRoute
import Mathlib.Tactic

/-! The marker is fresh even for input rows borrowed by the new root. -/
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

open Shield (More marker)

theorem install_cert (s : NavigationInstall.Mem)
    (first : s.reg 17=head) (count : s.reg 40=.scalar (arity:ℝ)) (present : es≠[])
    (tip : Ref addr (Arena.project s.heap) (.tip fallback) i)
    (stream : Forest addr (Arena.project s.heap) head (es.map Page.tip))
    (bounds : ∀e∈es,Bounds addr slot fb tag base e) (keep : Kept base (Arena.project s.heap))
    {after time peak} (call : NavigationInstall.program.Runs s after time peak) :
    ∃r d a,after.reg 45=.ptr r ∧ Held (Arena.project after.heap) r 3 (.ptr d) ∧
      Held (Arena.project after.heap) r 1 (.ptr a) ∧
      (∀i,marker after.heap d=some (.ptr i) → i∉s.heap.keys) ∧
      Encased addr slot fb tag base after.heap a
        (Sentinels.Symbolic.RecordKeys.Store.pack fallback es arity).ret := by
  obtain ⟨t,r,d,a,_,mk,_,seed,res,desc,_,arity_,hd,_,_,_,old,fresh,_⟩ := NavigationResidentCreate.create_runs s head first
  have kept : Kept (Arena.project s.heap) (core t.heap r d a []) := by
    rw [NavigationPageArena.flat];intro j row rd
    have live : j∈s.heap.keys := (Arena.project_keys s.heap) ▸ Finmap.mem_of_lookup_eq_some rd
    have nr : j≠r := fun eq => fresh r (by simp) (eq ▸ live)
    have nd : j≠d := fun eq => fresh d (by simp) (eq ▸ live)
    have na : j≠a := fun eq => fresh a (by simp) (eq ▸ live)
    simp only [Arena.clearedRows_lookup,List.mem_cons,List.not_mem_nil,or_false,nr,nd,na,↓reduceIte,Arena.project_lookup,old j live]
    simpa only [Arena.project_lookup] using rd
  have access : Kept base (core t.heap r d a []) := fun i row rd => kept _ _ (keep i row rd)
  obtain ⟨u,os,ns,_,_,_,_,build,_,_,_,ptr,state,_⟩ :=
    NavigationRepack.repack_preserving_runs addr slot id id t r fallback es arity [] [] seed hd
      (fun bad => (present bad).elim) res (arity_.trans count) (tip.mono kept) (stream.mono kept)
      (fun e mem => (bounds e (by simpa [present] using mem)).mono access)
  have assembled := plate_repack t seed hd present res (arity_.trans count) (tip.mono kept)
    (stream.mono kept) bounds access build
  have hold : Kept (Arena.project s.heap) (core (Arena.clearedRows t.heap []) r d a (More ∅ [])) := by
    simp [More];exact kept
  obtain ⟨u',_,_,rerun,_,same⟩ := Shield.repack addr slot t fallback es arity [] [] seed hd
    (fun bad => (present bad).elim) res (arity_.trans count) (tip.mono hold) (stream.mono hold)
    (fun e mem => (bounds e (by simpa [present] using mem)).mono (fun i row rd => hold i row (keep i row rd))) (Finset.empty_subset _)
  obtain rfl := PairPage.identical build rerun
  obtain ⟨_,dread,atD⟩ := state.tip.field
  obtain ⟨_,hit,atBase,_⟩ := state.base.ports
  rw [PairPage.identical call (Routine.seq_runs 0 mk build)]
  exact ⟨r,d,a,ptr,⟨_,LeafPage.data (localKept _ os _ _ dread),atD⟩,
    ⟨_,LeafPage.data (localKept _ os _ _ hit),atBase⟩,
    fun i hit => Shield.terminal mk first desc i (same.symm.trans hit),assembled⟩

theorem pair_cert (s : PairPage.Mem) {x y : Item α}
    (left : Bounds addr slot fb tag base x) (right : Bounds addr slot fb tag base y)
    (lo_ : s.reg 0=.ptr (addr x.data)) (hi_ : s.reg 1=.ptr (addr y.data))
    (keep : Kept base (Arena.project s.heap))
    {after time peak} (call : PairPage.program.Runs s after time peak)
    {cs} (ptr : after.reg 45=.ptr reg)
    (made : PairPage.Built addr slot fb tag x y s.heap after.heap reg d a cs ord xs) :
    (∀i,marker after.heap d=some (.ptr i) → i∉s.heap.keys) ∧
      Encased addr slot fb tag base after.heap a (PairPage.pair x y) := by
  obtain ⟨v,_,prep,head_,count,both⟩ := PairPage.prepare_runs s (left.mono keep) (right.mono keep) lo_ hi_
  obtain ⟨i,saved⟩ := both.saved
  have count_ : v.reg 40=.scalar ((2:ℕ):ℝ) := by simpa using count
  have bound (z) (mem : z∈[x,y]) : Bounds addr slot fb tag base z := by
    rcases List.mem_cons.mp mem with rfl|mem
    · exact left
    · obtain rfl := List.mem_singleton.mp mem;exact right
  have pass : Kept base (Arena.project v.heap) :=
    fun i row hit => NavigationSpliceRepack.projected both.earlier _ _ (keep i row hit)
  obtain ⟨t,_,_,_,_,_,_,_,_,_,run,_⟩ := NavigationInstall.install_runs addr slot v x [x,y] 2 head_ count_
    (by simp) saved both.forest (fun e he => (bound _ he).mono pass)
  obtain ⟨r,d',hd,found,desc,point,fresh,plate⟩ := install_cert (es:=[x,y]) v head_ count_ (by simp) saved both.forest bound pass run
  have same := PairPage.identical call (Routine.seq_runs 0 prep run)
  subst after
  obtain rfl := Word.ptr.inj (ptr.symm.trans found)
  obtain ⟨_,rd,p,_⟩ := made.created.resident.base.ports
  have eq : hd=a := Word.ptr.inj (Carry.field_unique point ⟨_,LeafPage.data (localKept _ ord _ _ rd),p⟩)
  rw [eq,PairPage.packed] at plate
  obtain ⟨_,read,edge⟩ := made.created.resident.tip.field
  have ed : d'=d := Word.ptr.inj (Carry.field_unique desc ⟨_,LeafPage.data (localKept _ ord _ _ read),edge⟩)
  subst d'
  exact ⟨fun i hit mem => fresh _ hit (Payload.kept both.earlier mem),plate⟩

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat.Rise.ChildEdit.Ancestor.Patch
