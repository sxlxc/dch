module
public import DCH.Unified.Merger.DisjointCoreFront.RetireIndexed
public import DCH.Unified.Merger.DisjointCoreFront.PatchBank
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreFront
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore
open TieBookWrapper (Heap Row leftRead rightRead)
open scoped Classical

open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (Split Mem volume)
open InitLane (Wide)

variable {d : Directory} {I J : Inputs} {K G : Finset Point} {p : Point}
  {b low : Bool} {xs : List Point} {f h : Heap} {u : Point → ℕ} {r k : ℕ}

def Supplied (d : Directory) (f : Heap) (w : Word) (low : Bool) (xs : List Point) : Prop :=
  low = false → ∃ ids, Packet10 d f w xs ids ∧ DirStored10 d f xs.toFinset

theorem supplied_replace {w : Word} {ids : List ℕ}
    (dir : DirStored10 d f (I.points ∪ xs.toFinset)) (pkt : Packet10 d f w xs ids) :
    Supplied d f w false xs :=
  fun _ => ⟨ids,pkt,fun q m => dir.1 q (Finset.mem_union_right _ m),
    dir.2.mono (show (↑xs.toFinset : Set Point) ⊆ ↑(I.points ∪ xs.toFinset : Finset Point)
      from fun _ m => Finset.mem_union_right _ m)⟩

def stage (b low : Bool) : Routine 35 10 :=
  .seq 8 retirePivot ((buildPatch b low).bank 19)

def fullStage (b low : Bool) := Routine.seq 8 (unpinPivot.toRoutine 8)
  (.seq 8 (stage b low) PatchIndex.finish)

def stageRoutine (b low : Bool) : Routine R_front 10 := (fullStage b low).bank spare

structure Staged (d : Directory) (b low : Bool) (xs : List Point) (h f : Heap)
    (root : Word) (a : Anchors) (t : Wide) : Prop where
  saved : Saved a root (bank t)
  patch : PatchRows d b low xs (a.rest h ∪ f) (t.base (R:=16) (K:=19))
  size : t.size + 3 = h.keys.card + f.keys.card + 3 * xs.length

theorem stagePrepared_runs {s : Wide} {a : Anchors}
    (e : PerturbedEdit I K b p xs J G low)
    (part : Split s.heap h f) (rd : Readable h a)
    (cur : s.reg 0 = .ptr a.pivot.addr) (pt : a.pivot.point = real K b p)
    (base : a.pivot.base = some (d.base p)) (input : Supplied d f (s.reg 1) low xs) :
    ∃ t, (stage b low).Runs s t (87*xs.length+62) (s.size+3*xs.length) ∧
      Staged d b low xs h f (s.reg 9) a t := by
  obtain ⟨m,one,cut,save,load,head⟩ := retirePivot_runs part rd cur
  have ready : Ready d xs low (m.base (R:=16) (K:=19)) := by
    cases low
    · obtain ⟨ids,pkt,dir⟩ := input rfl
      have sub : SymbolicCreate.HeapSub f m.heap := by
        intro i q lk
        rw [cut.eq]
        exact rightRead cut.sep lk
      rw [← head] at pkt
      exact ⟨ids,InitLane.packet_keep sub pkt,InitLane.dir_keep sub dir⟩
    cases e
    have first := load.base
    have x := load.x
    have y := load.y
    rw [base] at first
    rw [pt] at x y
    exact ⟨p,rfl,first,x,y⟩
  obtain ⟨v,two,rows⟩ := buildPatch_runs b ready
  have call := (buildPatch b low).bank_runs (bank m) two
  unfold bank at call
  rw [Store.extend_base] at call
  have n := rest_size rd
  have sz : m.size + 3 = s.size := by rw [Store.size,Store.size,part.size,cut.size];omega
  have out := rows.size
  change v.size = m.heap.keys.card + _ at out
  rw [cut.size] at out
  change PatchRows d b low xs m.heap v at rows
  rw [cut.eq] at rows
  refine ⟨_,(Routine.seq_runs 8 one call).mono (by omega) ?_,?_,?_,?_⟩
  · change max s.size (m.size + 3*xs.length + 1) ≤ _
    omega
  · have eq : bank (v.extend (bank m)) = bank m := by
      funext i
      simp [bank,Store.extra,Store.extend]
    change Saved a _ (bank (v.extend (bank m)))
    rw [eq];exact save
  · rw [Store.base_extend];exact rows
  change v.size + 3 = _
  omega

/-- Read the anchor from the cache, release all four pivot rows and build
the detached replacement packet. -/
theorem stageRoutine_runs {s : Store R_front 10} (rep : CoreRep d r I K u k h)
    (e : PerturbedEdit I K b p xs J G low) (part : Split s.heap h f)
    (root : (wide s).reg 9 = .ptr r) (cur : (wide s).reg 0 = .ptr (u p))
    (input : Supplied d f ((wide s).reg 1) low xs) :
    ∃ t a x g tab, (stageRoutine b low).Runs s t (96*xs.length+87)
      (C_core * volume I + f.keys.card + 4*xs.length) ∧ LiveGraph x r g h tab ∧ Logical x I K u ∧
      Located x b a ∧ Readable g a ∧ a.pivot.addr = u p ∧
      ∃ v, Staged d b low xs (Placement.unmount h a.pivot a.row (tab a.pivot)) f (.ptr r) a v ∧
        PatchIndex.Result v (wide t) b low xs := by
  obtain ⟨x,g,tab,live,l,base,_⟩ := rep.layout
  have dir : Bases d I x g := ⟨fun q m n => base.outside q m
    (Finmap.mem_keys.mpr (live.placed.old (Finmap.mem_keys.mp n))),base.inj,base.realBase⟩
  obtain ⟨a,src,read,eq,pt,addr,_⟩ := locate_pivot live.graph l dir e.pivot.1 e.pivot.2.1
  obtain ⟨i,hi,key,_⟩ := src.source
  have m : a.pivot ∈ x.all := inAll (key ▸ List.getElem_mem hi : a.pivot ∈ x.lane b)
  obtain ⟨y,first,sp,rd,top,packet_,nine⟩ := unpinPivot_runs (s:=wide s) live part m read
    (cur.trans (congrArg Word.ptr eq.symm))
  obtain ⟨v,go,out⟩ := stagePrepared_runs e sp rd top pt addr (by rw [packet_];exact input)
  rw [nine,root] at out
  obtain ⟨q,last,result⟩ := PatchIndex.finish_runs out.patch
  have sz : y.size ≤ s.size := first.output_size
  have sz' := go.output_size
  have run : (fullStage b low).Runs (wide s) q (96*xs.length+87) (s.size+4*xs.length) :=
    (Routine.seq_runs 8 first (Routine.seq_runs 8 go last)).mono (by omega)
      (by change max s.size (max (y.size+3*xs.length) (v.size+xs.length)) ≤ _;omega)
  have call := (fullStage b low).bank_runs (s.extra (R:=35) (K:=spare)) run
  unfold wide at call
  rw [Store.extend_base (R:=35) (K:=spare) s] at call
  refine ⟨_,a,x,g,tab,call.mono le_rfl ?_,live,l,src,read,eq,?_⟩
  · rw [Store.size,part.size]
    have := rep.live_space
    omega
  unfold wide
  rw [Store.base_extend q (s.extra (R:=35) (K:=spare))]
  exact ⟨v,out,result⟩

end DCH.Unified.Merger.DisjointCoreFront
