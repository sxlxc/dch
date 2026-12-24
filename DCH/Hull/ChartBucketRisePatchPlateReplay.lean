module

public import DCH.Hull.ChartBucketRisePatchPlateProtect
import Mathlib.Tactic

/-! Relate the protected arena to the exact rows surviving physical retirement. Only the allocated rows of the new historical index participate. -/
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

def Generated (addr slot : α→ℕ) (fb : Row) (tag : Point→ℕ) (base : Rows 4)
    (before after : Rows 6) (st : Sentinels.Symbolic.RecordKeys.Store α) (side lo hi : ℕ) :=
  ∃p A,Plate addr (Pin addr slot fb tag base) (Arena.project after) st p A side lo hi ∧
    sideArea A side lo hi ⊆ after.keys\before.keys

theorem plate_replay (s : NavigationReplay.Mem)
    (sec : SecondaryHeader.At s.heap reg a image n) (owned : Owned s.heap a xs)
    (private_ : Foreign xs reg a image)
    (resident : s.reg 45=.ptr reg) (arity : s.reg 40=.scalar (st.arity:ℝ))
    (source : Source addr slot id fb tag s.heap reg st a root xs)
    (bounds : ∀e∈PageCollectMachine.items st.dir,Bounds addr slot fb tag base e)
    (keep : Kept base (sourceRows s.heap a xs))
    (above : ∀i∈a::xs,∃j∈s.heap.keys,j∉a::xs ∧ i<j)
    {after time peak} (call : NavigationReplay.program.Runs s after time peak) :
    ∃side lo hi,after.reg 0=.ptr lo ∧ after.reg 21=.ptr hi ∧ after.reg 22=.ptr side ∧
      Generated addr slot fb tag base s.heap after.heap st side lo hi := by
  obtain ⟨page,pr,_,_⟩ := sec.ports
  obtain ⟨_,hr,_⟩ := sec.header
  obtain ⟨view,located,key⟩ := source.entry
  change (Arena.project (F:=4) s.heap).lookup reg=some view at located
  rw [Arena.project_lookup,pr] at located
  obtain rfl := Option.some.inj located
  have edge : page 0=.ptr root := key
  let m := ((s.put 0 (.ptr root)).put 41 .nil).put 44 .nil
  have prep : NavigationReplay.args.exec s=some m := by
    simp [NavigationReplay.args,ops,Script.exec,Atom.exec,Assignment.eval,Store.put,m,resident,pr,edge]
  have live : (a::xs).toFinset⊆s.heap.keys := by
    intro i mem
    rcases List.mem_cons.mp (List.mem_toFinset.mp mem) with rfl|in_
    · exact Finmap.mem_of_lookup_eq_some hr
    · exact owned.managed.live (List.mem_toFinset.mpr in_)
  obtain ⟨b,ns,side,lo,hi,build_,left,right,dest,nav,managed,created,head,_,same,_⟩ :=
    NavigationProtectedRefresh.build_runs addr slot (m.base (K:=1)) st (a::xs) source.ordinary rfl arity
      source.canonical source.bounds live above rfl rfl
  obtain ⟨p,A,_,_,_,l,h,j,plate,fresh⟩ := plate_protected (m.base (K:=1)) source.ordinary rfl arity
    source.canonical bounds keep live above rfl rfl build_
  obtain rfl := Word.ptr.inj (left.symm.trans l)
  obtain rfl := Word.ptr.inj (right.symm.trans h)
  obtain rfl := Word.ptr.inj (dest.symm.trans j)
  let t := b.extend (m.extra (K:=1) (R:=45))
  have build := NavigationProtectedRefresh.program.bank_runs (m.extra (K:=1) (R:=45)) build_
  rw [Store.extend_base] at build
  have stay {i} (hit : i∈s.heap.keys) : t.heap.lookup i=s.heap.lookup i := by
    obtain ⟨r,rd⟩ := Finmap.mem_iff.mp hit
    exact (same _ _ rd).trans rd.symm
  have prev : Owned t.heap a xs := owned.move (stay (Finmap.mem_of_lookup_eq_some hr))
    (fun i mem => stay (owned.managed.live (List.mem_toFinset.mpr mem)))
  have current := NavigationRetirement.base_move sec (stay (Finmap.mem_of_lookup_eq_some pr))
    (stay (Finmap.mem_of_lookup_eq_some hr)) (fun i mem => stay (sec.state.live mem))
  have sep (i) (hit : i∈ns) : i∉xs ∧ i≠a := by
    have absent := (Finset.mem_sdiff.mp (created ▸ List.mem_toFinset.mpr hit)).2
    exact ⟨fun bad => absent (owned.managed.live (List.mem_toFinset.mpr bad)),fun eq => absent (eq ▸ Finmap.mem_of_lookup_eq_some hr)⟩
  obtain ⟨u,go,_,_,_,_,_,ll,hh,jj,_,_,frame,_,_,_⟩ :=
    NavigationRetirement.retire_runs addr slot id (fun _ => lo) t reg st xs ns current prev private_ managed sep nav
      (source.indexed.mono (NavigationReplay.pruned_mono (a::xs) same)) rfl resident dest left right head
  have run := Routine.seq_runs 0 (NavigationReplay.args.sound 0 prep).1 (Routine.seq_runs 0 build go)
  rw [PairPage.identical call run]
  have final_ : Plate addr (Pin addr slot fb tag base) (Arena.project u.heap) st p A side lo hi := by
    apply plate.move _ (fun _ _ _ _ rd => rd)
    intro i hit
    obtain ⟨x,y⟩ := sep i (List.mem_toFinset.mp (created.symm ▸ fresh hit))
    rw [Arena.project_lookup,Arena.project_lookup,frame i y x];rfl
  refine ⟨side,lo,hi,ll,hh,jj,p,A,final_,?_⟩
  intro i hit
  have present := final_.live hit
  rw [Arena.project_keys] at present
  exact Finset.mem_sdiff.mpr ⟨present,(Finset.mem_sdiff.mp (fresh hit)).2⟩

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat.Rise.ChildEdit.Ancestor.Patch
