module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CodecReroute
import Mathlib.Tactic

/-! The full logical lane heap after a deep edit has exactly the compressed mask realized by its physical splice. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreCreate DisjointCoreWindow SpineCore
open TieBookWrapper (Heap Row Split Mem Code Micro Name)
open FingerTree24Mut (Step)
open PerturbCmp Filter
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {h g f : Heap} {root i j : ℕ} {d : Bool} {l r v : Loc} {vs : List Loc}
  {s : Mem} {c : Cut} {x : Data} {pre tail xs ys : List Loc} {row : Row}
  {I : Inputs} {K : Finset Point} {u : Name} {enc : Bool}

open DisjointCoreFront SpineFront CutList
variable {b flip : Bool} {a : Anchors} {J : Inputs} {G : Finset Point}
  {lo hi : Loc} {pkt : List Point} {y : Data} {τ : Params}

open ArchivePath TaggedLane
variable {start : State} {owner : TaggedPoint → Word}

open DCH.JoinDelete.Physical (Directory)
open SymbolicApply
variable {D : Directory}

open Extract
variable {p : Point} {k : ℕ}

variable {idx : IncidentRec} {base outer extra patch z : Heap} {tab : IncidentTable}
  {s t : Full} {e : Option Endpoints}

abbrev laneHeap (a : Anchors) (idx : IncidentRec) (h patch : Heap) (lo hi : Loc)
    (e : Option Endpoints) :=
  DisjointCoreWindow.linked (patch ∪ stripped a idx h) (pins lo) (pins hi) e

theorem Inside.mask (w : Inside root I J K G u b false p pkt h g x a lo hi)
    (model : Forecast x y I J K G b false a lo hi pkt vs)
    (fresh : Packed (fun i => i ∈ vs.map Loc.addr) patch z)
    (fields : PacketFields patch b vs) (sep : patch.Disjoint h)
    (e : Option Endpoints) :
    Compressed y (laneHeap a idx h patch lo hi e) (laneHeap a idx g z lo hi e) := by
  have deep (i) := w.buried.mask (i:=i) w.layout w.ends model w.call.pivot.2.2.2
  have live {i} (m : i ∈ vs.map Loc.addr) : i ∈ patch := by
    obtain ⟨v,mv,rfl⟩ := List.mem_map.mp m
    exact Finmap.mem_of_lookup_eq_some (fields.rows _ mv).choose_spec.1
  have mem {i} (m : Deep x i) : i ∈ h := by
    obtain ⟨_,_,_,lg,ov⟩ := w.layout.physical
    obtain ⟨v,mv,rfl,_⟩ := m.loc
    exact Finmap.mem_of_lookup_eq_some ((vertex lg ov mv).loc).choose_spec.1
  apply link
  apply Packed.merge
  · apply fresh.change
    intro i mi
    rw [deep]
    exact ⟨Or.inr,fun m => m.resolve_left fun h => sep _ mi (mem h.1)⟩
  apply (strip w.packed _ _).change
  intro i mi
  rw [deep]
  simp only [stripped,Anchors.rest,Finmap.mem_erase] at mi
  exact ⟨fun m => .inl ⟨m,mi.1⟩,fun m => (m.resolve_right
    (fun n => sep _ (live n) mi.2.2.2.2)).1⟩

structure Linked (root : ℕ) (I J : Inputs) (K G : Finset Point) (u : Name)
    (b : Bool) (p : Point) (pkt : List Point) (h g f : Heap)
    (s t : Full) (x y : Data) (a : Anchors) (lo hi : Loc)
    (tab : IncidentTable) (patch : Heap) (vs : List Loc) (e : Option Endpoints) : Prop where
  inside : Inside root I J K G u b false p pkt h g x a lo hi
  graph : ∃ base outer, LiveGraph x root base outer tab ∧ SpineOverlay x outer h
  guards : Guards a (tab a.pivot) h lo hi
  model : Forecast x y I J K G b false a lo hi pkt vs
  cuts : y.cuts = x.cuts
  frame : Split s.heap g f
  fresh : patch.Disjoint h ∧ patch.Disjoint f
  packet : ∃ v, PacketReady x a lo hi pkt patch vs v ∧
    Ends (mainBank (aux v)) patch (vs.map Loc.addr) (vs.map Loc.node) e
  occupied : t.size + 4 = s.size + 4*pkt.length
  keep : ∀ i : Fin 124, i.val < 2 ∨ 4 < i.val → (low (core t)).reg i = (low (core s)).reg i
  picks : Picks (SpineFront.bank (core t)) x lo a.pivot hi (s.reg (main 1))
  packed : ∃ final, Split t.heap final f ∧
    Compressed y (laneHeap a (tab a.pivot) h patch lo hi e) final
  birth : ∀ v ∈ vs, v.incident = none ∧ v.point.pt ∈ pkt ∧
    ∀ D, Supplied D f (s.reg (main 1)) false pkt → v.base = InitLane.baseOf D v.point
  blank_rim : ∀ v ∈ vs, BlankRim patch v

def replaceLane := Routine.seq (main 19) entry splicePacket

theorem Inside.replaceLane_runs (w : Inside root I J K G u b false p pkt h g x a lo hi)
    (sp : Split s.heap g f) (ptr : s.reg (main 2) = .ptr (u p))
    (input : Supplied D f (s.reg (main 1)) false pkt) :
    ∃ t y tab patch vs e, replaceLane.Runs s t (104*pkt.length+143) (s.size+4*pkt.length+1) ∧
      Linked root I J K G u b p pkt h g f s t x y a lo hi tab patch vs e := by
  obtain ⟨base,outer,tab,live,ov⟩ := w.layout.physical
  have guards := w.guards live ov
  obtain ⟨v,run,low_,pick,res⟩ := w.entry_runs sp ptr input
  obtain ⟨k,z,vs,e,part,mask,sz,pts,⟨raw,asgn⟩,fields,tag,assets,chart,
    separate,ends,nil,origin⟩ := res.result
  have fresh : k.Disjoint h ∧ k.Disjoint f := by
    have a := part.sep
    rw [sp.eq] at a
    obtain ⟨l,r⟩ := rows_disjoint_union_right.mp a
    exact ⟨fun i m n => l _ (mask.mem.mpr m) (w.packed.mem.mpr n),
      fun i m => r _ (mask.mem.mpr m)⟩
  have rawpts : raw.map Loc.point = packet false b pkt := by
    rw [asgn,assigned_points] at pts;exact pts
  obtain ⟨y,model,cuts⟩ := w.forecast rawpts
  rw [←asgn] at model
  have physical := guards.pack w.packed
  have split : Split v.heap z (g ∪ f) := by rw [←sp.eq];exact part
  obtain ⟨t,go,result,size,keep⟩ := splice_runs pick split sp.sep physical ends mask separate nil
  let bit : Word := .scalar (if packetAlive x a.pivot.side a false pkt then 1 else 0)
  let ghost : Full := ⟨Function.update v.reg Release.alivePort bit,k ∪ s.heap⟩
  have banks : (mainBank (aux ghost)).reg = (mainBank (aux v)).reg := by
    funext i
    exact Function.update_of_ne (scratch.injective.ne (separate_mark (Fin.castAdd 89 i) _)) ..
  have ghostEnds : Ends (mainBank (aux ghost)) k (vs.map Loc.addr) (vs.map Loc.node) e := by
    have eq := congrArg (fun reg => Store.mk reg (k ∪ s.heap) : _ → InitLane.Wide) banks
    change mainBank (aux ghost) = _ at eq
    rw [eq]
    exact ends
  have ready : PacketReady x a lo hi pkt k vs ghost := by
    rw [←w.plan.side] at pts fields
    exact ⟨sz,pts,fields,tag,assets,chart,separate,⟨e,ghostEnds⟩,(congrFun banks 8).trans nil,
      Function.update_self ..,raw,asgn⟩
  refine ⟨t,y,tab,k,vs,e,(Routine.seq_runs (main 19) run go).mono (by omega)
    (max_le le_rfl run.output_size),w,⟨base,outer,live,ov⟩,guards,model,cuts,sp,fresh,
    ⟨ghost,ready,ghostEnds⟩,?_,?_,?_,⟨_,result,w.mask model mask fields fresh.1 e⟩,?_,fun _ m => (origin _ m).2.2⟩
  · rw [size,Store.size,show v.heap.keys.card = _ from part.size,mask.keys,sz,Nat.add_comm];rfl
  · intro i hi
    exact (keep (Fin.castAdd 16 i) hi).trans (congrFun low_ i)
  · have same : SpineFront.bank (core t) = SpineFront.bank (core v) :=
      funext fun i => keep (Fin.natAdd 124 i) (.inr (by simp;omega))
    rw [same];exact pick
  intro v mv
  have mem : v.point.pt ∈ pkt := by
    have m := List.mem_map_of_mem (f:=Loc.point) mv
    rw [pts,packet] at m
    obtain ⟨q,mq,eq⟩ := List.mem_map.mp m
    rw [←eq]
    exact mq
  exact ⟨(origin v mv).1,mem,fun _ test => supplied_names input test mem (origin v mv).2.1⟩

end DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
