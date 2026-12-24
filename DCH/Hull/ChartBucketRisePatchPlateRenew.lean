module

public import DCH.Hull.ChartBucketRisePatchPlateReplay
import Mathlib.Tactic

/-! The temporary guard used during historical renewal lies outside all newly allocated rows. Discharging it preserves the complete machine layout. -/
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

theorem plate_renew (s : NavigationRenewal.Mem)
    (sec : SecondaryHeader.At s.heap reg a image n) (owned : Owned s.heap a xs)
    (private_ : Foreign xs reg a image)
    (resident : s.reg 45=.ptr reg) (arity : s.reg 40=.scalar (st.arity:ℝ))
    (source : Source addr slot id fb tag s.heap reg st a root xs)
    (bounds : ∀e∈PageCollectMachine.items st.dir,Bounds addr slot fb tag base e)
    (keep : Kept base (sourceRows s.heap a xs))
    {after time peak} (call : NavigationRenewal.program.Runs s after time peak) :
    ∃side lo hi,after.reg 0=.ptr lo ∧ after.reg 21=.ptr hi ∧ after.reg 22=.ptr side ∧
      Generated addr slot fb tag base s.heap after.heap st side lo hi := by
  let g := s.heap.keys.sup Nat.succ
  let pad : NavigationRenewal.Mem := ⟨Function.update s.reg 46 (.ptr g),s.heap.insert g (fun _=>.nil)⟩
  let inp := pad.base (R:=46) (K:=1)
  have gt {i} (mem : i∈s.heap.keys) : i<g := Finset.le_sup (f:=Nat.succ) mem
  have free : g∉s.heap.keys := fun hit => Nat.lt_irrefl _ (gt hit)
  have extra : inp.heap.keys=Insert.insert g s.heap.keys := by
    ext i;simp [inp,pad,Store.base,Finmap.mem_keys]
  have gz : g∈inp.heap.keys := extra ▸ Finset.mem_insert_self ..
  have same {i} (mem : i∈s.heap.keys) : inp.heap.lookup i=s.heap.lookup i := Finmap.lookup_insert_of_ne _ (gt mem).ne
  have pass (i) (r) (rd : s.heap.lookup i=some r) : inp.heap.lookup i=some r := (same (Finmap.mem_of_lookup_eq_some rd)).trans rd
  obtain ⟨_,pr,_⟩ := sec.ports
  obtain ⟨_,hr,_⟩ := sec.header
  have pageLive := Finmap.mem_of_lookup_eq_some pr
  have hdrLive := Finmap.mem_of_lookup_eq_some hr
  have oldLive {i} (hit : i∈xs) : i∈s.heap.keys := owned.managed.live (List.mem_toFinset.mpr hit)
  have live {i} (hit : i∈a::xs) : i∈s.heap.keys := by
    rcases List.mem_cons.mp hit with rfl|x;exact hdrLive;exact oldLive x
  have apart : g∉a::xs := fun hit => free (live hit)
  have sec' := NavigationRetirement.base_move sec (same pageLive) (same hdrLive) (fun i mem => same (sec.state.live mem))
  have owned' := owned.move (same hdrLive) (fun i hit => same (oldLive hit))
  have projection := NavigationReplay.pruned_mono (a::xs) pass
  have src' : Source addr slot id fb tag inp.heap reg st a root xs :=
    ⟨source.entry.mono (NavigationSpliceRepack.projected pass),source.ordinary.mono projection,
      source.canonical,fun e he => (source.bounds e he).mono projection,source.indexed.mono projection⟩
  have above : ∀i∈a::xs,∃j∈inp.heap.keys,j∉a::xs ∧ i<j := fun _ mem => ⟨g,gz,apart,gt (live mem)⟩
  obtain ⟨m,_,_,_,_,body,_,_,_,_,_,_,_,_,_,_,_,_,_,frame,_⟩ :=
    NavigationReplay.replay_runs addr slot id id inp reg st xs sec' owned' private_ resident src'.entry arity
      src'.ordinary src'.canonical src'.bounds src'.indexed above
  obtain ⟨side,lo,hi,ll,hh,jj,p,A,plate,fresh⟩ :=
    plate_replay inp sec' owned' private_ resident arity src' bounds
      (fun i row rd => projection i row (keep _ _ rd)) above body
  let b := m.extend (pad.extra (R:=46) (K:=1))
  have saved : b.heap.lookup g=some (fun _=>Word.nil) :=
    (frame g (gt hdrLive).ne' (fun bad => free (oldLive bad)) gz).trans (Finmap.lookup_insert _)
  have run := NavigationReplay.program.bank_runs (pad.extra (R:=46) (K:=1)) body
  change (NavigationReplay.program.bank 1).Runs ((pad.base (K:=1)).extend (pad.extra (R:=46) (K:=1))) b _ _ at run
  rw [Store.extend_base] at run
  have end_ := Arena.freePtr_runs (R:=43) (F:=4) b 46 (show b.reg 46=.ptr g from rfl) (Finmap.mem_of_lookup_eq_some saved)
  have all_ := Routine.seq_runs 0 (Arena.blankPtr_runs (R:=43) (F:=4) s 46) (Routine.seq_runs 0 run end_)
  rw [PairPage.identical call all_]
  have away (i) (hit : i∈sideArea A side lo hi) : i≠g := fun eq => (Finset.mem_sdiff.mp (fresh hit)).2 (eq ▸ gz)
  refine ⟨side,lo,hi,ll,hh,jj,p,A,plate.move ?_ (fun _ _ _ _ rd => rd),?_⟩
  · intro i hit
    change (Arena.project (F:=4) (b.heap.erase g)).lookup i=_
    rw [Arena.project_lookup,Arena.project_lookup,Finmap.lookup_erase_ne (away _ hit)];rfl
  · intro i hit
    obtain ⟨seen,off⟩ := Finset.mem_sdiff.mp (fresh hit)
    rw [extra] at off
    refine Finset.mem_sdiff.mpr ⟨?_,fun bad => off (Finset.mem_insert_of_mem bad)⟩
    change i∈(b.heap.erase g).keys
    rw [Finmap.keys_erase]
    exact Finset.mem_erase.mpr ⟨away i hit,seen⟩

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat.Rise.ChildEdit.Ancestor.Patch
