module
public import DCH.Unified.Merger.SpineFront.Conflict
public import DCH.Unified.Merger.PhysMergerStep.Singleton
import all DCH.Unified.Merger.SpineFront.FirstLayout
import all DCH.Unified.Merger.SpineFront.Layout
import all DCH.Unified.Merger.SpineCore.Create
import all DCH.Unified.Merger.DisjointCoreCreate
import Mathlib.Tactic

/-! Before linking the spine, the lane and cut lists can already be recovered
from the header and read-only coordinates. This proves the legacy fixed-tip
precondition for the initial call, independently of the chosen graph witness. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineFront
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow PerturbCmp Filter SpineCore
open TieBookWrapper (Heap Row Split Name volume Returned values)
open DCH.JoinDelete.Physical (Directory)
open scoped Classical

section
variable {x y : Data} {r : ℕ} {h a b : Heap} {tx ty : IncidentTable} {d : Bool}

private theorem path_addresses {mode : SpineCore.Phase} {l m : List SpineCore.Entry}
    (left : SpineCore.Path h mode l) (right : SpineCore.Path h mode m)
    (start : SpineCore.head l = SpineCore.head m) : l.map Prod.fst = m.map Prod.fst := by
  induction l generalizing m with
  | nil => cases m <;> first | rfl | contradiction
  | cons i l ih =>
    cases m with
    | nil => contradiction
    | cons j m =>
      obtain ⟨s,ls,tail,_⟩ := left.1.read
      obtain ⟨t,lt,rest,_⟩ := right.1.read
      have addr : i.1 = j.1 := Word.ptr.inj start
      rw [addr] at ls
      cases Option.some.inj (ls.symm.trans lt)
      exact congrArg₂ List.cons addr (ih left.2 right.2 (tail.symm.trans rest))

private theorem tagged_eq {p q : TaggedPoint} {i j : ℕ}
    (e : i = j) (lp : SymbolicCreate.TaggedPointRow h i p)
    (lq : SymbolicCreate.TaggedPointRow h j q) : p = q := by
  subst j
  obtain ⟨s,ls,a,b,c⟩ := lp
  obtain ⟨t,lt,f,g,k⟩ := lq
  cases Option.some.inj (ls.symm.trans lt)
  have xy := Prod.ext (Word.scalar.inj (a.symm.trans f)) (Word.scalar.inj (b.symm.trans g))
  have tag := Tag.code_injective (Nat.cast_injective (R:=ℝ) (Word.scalar.inj (c.symm.trans k)))
  cases p
  cases q
  exact congrArg₂ TaggedPoint.mk xy tag

private theorem nilFrame (g : Heap) : Split g g ∅ :=
  ⟨Finmap.union_empty.symm,rows_disjoint_comm (TieBookWrapper.emptySep _)⟩

/-- The two address chains and three scalar fields determine all the data
used in the chord predicate. No semantics of the second graph are needed. -/
theorem chord_input_of_live (live : LiveGraph x r a h tx) (chords : Chords x d) :
    ChordInput r h d := by
  intro y b ty alt
  have header := Option.some.inj
    ((Placement.header live.graph (fun _ m => List.mem_toFinset.mp m) live.placed).symm.trans
      (Placement.header alt.graph (fun _ m => List.mem_toFinset.mp m) alt.placed))
  have lane : (x.lane d).map Loc.addr = (y.lane d).map Loc.addr := by
    have eq : SpineCore.head (jobs x d .lane) = SpineCore.head (jobs y d .lane) := by
      simp only [SpineCore.head,jobs,List.map_map,Function.comp_def,laneEntry]
      cases d
      · exact congrFun header 0
      exact congrFun header 1
    simpa only [jobs,List.map_map,laneEntry,Function.comp_def] using
      path_addresses (paths live d .lane) (paths alt d .lane) eq
  have cuts : (x.cuts d).map Cut.addr = (y.cuts d).map Cut.addr := by
    have eq : SpineCore.head (jobs x d .cut) = SpineCore.head (jobs y d .cut) := by
      simp only [SpineCore.head,jobs,List.map_map,Function.comp_def,cutEntry]
      cases d
      · exact congrFun header 6
      exact congrFun header 7
    simpa only [jobs,List.map_map,cutEntry,Function.comp_def] using
      path_addresses (paths live d .cut) (paths alt d .cut) eq
  have sub : (x.lane d).map Loc.point ⊆ (y.lane d).map Loc.point := by
    intro p mp
    obtain ⟨v,mv,rfl⟩ := List.mem_map.mp mp
    have addr := List.mem_map_of_mem (f:=Loc.addr) mv
    rw [lane] at addr
    obtain ⟨w,mw,aw⟩ := List.mem_map.mp addr
    obtain ⟨_,lk,cache,_⟩ := adjacent_row live (nilFrame h) mv true
    obtain ⟨_,rd,other,_⟩ := adjacent_row alt (nilFrame h) mw true
    rw [aw] at rd
    cases Option.some.inj (lk.symm.trans rd)
    have key := Word.ptr.inj (other.symm.trans cache)
    exact List.mem_map.mpr ⟨w,mw,tagged_eq (h:=h) key
      ⟨_,alt.placed.cache _ (List.mem_toFinset.mpr (inAll mw)),rfl,rfl,rfl⟩
      ⟨_,live.placed.cache _ (List.mem_toFinset.mpr (inAll mv)),rfl,rfl,rfl⟩⟩
  intro c mc
  have addr := List.mem_map_of_mem (f:=Cut.addr) mc
  rw [←cuts] at addr
  obtain ⟨z,mz,az⟩ := List.mem_map.mp addr
  obtain ⟨_,_,lk⟩ := live_cut_row live (nilFrame h) mz
  obtain ⟨_,_,rd⟩ := live_cut_row alt (nilFrame h) mc
  rw [az] at lk
  have eq := Option.some.inj (lk.symm.trans rd)
  have left : z.left.cache = c.left.cache := Word.ptr.inj (congrFun eq 0)
  have right : z.right.cache = c.right.cache := Word.ptr.inj (congrFun eq 1)
  have a := live_ends live (nilFrame h) mz
  have b := live_ends alt (nilFrame h) mc
  rw [←tagged_eq left (Cut.tagged a.1) (Cut.tagged b.1),
      ←tagged_eq right (Cut.tagged a.2) (Cut.tagged b.2)]
  exact ⟨sub (chords z mz).1,sub (chords z mz).2⟩
end

open DisjointCoreCreate
/-- Core initialization, with both first-call chord conditions and the original
time, potential, ownership, packet and peak-space bounds. -/
theorem createCore_with_chords (D : Directory) (I : Inputs) (start : Store R_core 10)
    (f : Heap) (a b : List ℕ)
    (legal : I.Legal) (heap : start.heap = f) (dir : DirStored10 D f I.points)
    (left : Packet10 D f (start.reg ⟨0,by have := hregs;omega⟩) I.left a)
    (right : Packet10 D f (start.reg ⟨1,by have := hregs;omega⟩) I.right b)
    (na : a.Nodup) (nb : b.Nodup) :
    ∃ t root u cost h work,
      createCoreRoutine.Runs start t work (C_create * volume I + f.keys.card) ∧
      t.reg ⟨9,by have := hregs;omega⟩ = .ptr root ∧ CoreRep D root I ∅ u cost h ∧
      Returned (values D I ∅ u) t.heap h f (t.reg ⟨0,by have := hregs;omega⟩) I.visible ∧
      work + cost ≤ C_create * volume I ∧
      ∀ d, ChordInput root h d := by
  have _nodup := And.intro na nb
  obtain ⟨v,x,u,g,L,one,filled⟩ := buildOwners_runs D I start f a b legal heap dir left right
  obtain ⟨w,root,cost,j,closeWork,y,two,top,pub,seed,fee,fixed,out,price⟩ := SpineFront.close_first filled dir
  have pos : 1 ≤ volume I := by unfold volume; omega
  have limit := DisjointCoreCreate.total C_core ownerRate _ _ _ _ _ pos one.output_size price
  have before := (Routine.seq_runs (Bands.pin 8) one two).mono le_rfl limit.1
  obtain ⟨a₀,eq,sep,off,tape⟩ := out.parts
  obtain ⟨part,af⟩ := (show Split w.heap a₀ (j ∪ f) from ⟨eq,sep⟩).swap off
  obtain ⟨graph,logic,baseDir⟩ := pub
  obtain ⟨v₀,g',tab,run₀,part₀,live,rootPtr,tapePtr⟩ :=
    DisjointCore.Origins.populate_runs graph logic seed part top
  obtain ⟨z,three,eq₀⟩ := inCore_runs run₀
  subst v₀
  obtain ⟨final,gf⟩ := part₀.swap af
  have stored : Bases D I y g' := by
    refine ⟨?_,baseDir.inj,baseDir.realBase⟩
    intro q mq hit
    exact gf _ (Finmap.mem_keys.mp hit) (Finmap.mem_of_lookup_eq_some (dir.1 q mq).choose_spec.1)
  have cap := logic.capacity
  unfold slots at cap
  have pop := three.mono (show _ ≤ 39500 * volume I by have := logic.size; omega)
    (Nat.add_le_add_left logic.size w.size)
  have full := Routine.seq_runs (Bands.pin 8) before pop
  have bounds : max ((C_core + ownerRate + 3257) * volume I + f.keys.card)
      (w.size + 8 * volume I) ≤ C_create * volume I + f.keys.card ∧
      ownerRate * volume I + 1 + closeWork + 1 + 39500 * volume I + cost ≤ C_create * volume I := by
    have size := before.output_size
    have paid := limit.2
    unfold C_create
    simp only [Nat.add_mul,Store.size] at size paid ⊢
    omega
  exact ⟨z,root,u,cost,g',_,full.mono le_rfl bounds.1,rootPtr,
    ⟨y,j,tab,live,logic,stored,fee⟩,
    ⟨a₀,final.eq,final.sep,gf,by rw [←tapePtr] at tape; exact tape⟩,bounds.2,
    fun d => chord_input_of_live live (fixed d)⟩

end DCH.Unified.Merger.SpineFront

namespace DCH.Unified.Merger.PhysMergerStep
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow
open TieBookWrapper (Heap Row Split Name)
open scoped Classical
open DCH.JoinDelete.Physical (Directory)

/-- In particular, the single-point deletion starts from a freshly built core. -/
theorem single_call_with_chords (p : Point) :
    ∃ (d : Directory) (r k : ℕ) (u : Name) (h f : Heap) (s : Opening.Mem),
      CoreRep d r (single p) ∅ u k h ∧ ChordInput r h true ∧ Split s.heap h f ∧
      (mainBank s).reg 0 = .ptr (u p) ∧ (mainBank s).reg 9 = .ptr r ∧
      DirStored10 d f (single p).points ∧ Supplied d f ((mainBank s).reg 1) false [] := by
  let d : Directory := ⟨fun _ => 0,fun _ => 0,fun _ => none⟩
  let base : Row := fun i => if i.val = 0 then .scalar p.1 else .scalar p.2
  let pkt : Row := fun i => if i.val = 0 then .ptr 0 else .nil
  let f := ((∅ : Heap).insert 1 pkt).insert 0 base
  let start : Store R_core 10 := ⟨fun i => if i.val = 1 then .ptr 1 else .nil,f⟩
  have ds : DirStored10 d f (single p).points := by
    rw [show (single p).points = {p} by simp [single,Inputs.points]]
    refine ⟨?_,by simp⟩
    intro q m
    rw [Finset.mem_singleton.mp m]
    exact ⟨base,Finmap.lookup_insert _,rfl,rfl⟩
  have read : f.lookup 1 = some pkt := by
    unfold f
    rw [Finmap.lookup_insert_of_ne _ (by decide : (1:ℕ) ≠ 0),Finmap.lookup_insert]
  obtain ⟨t,r,u,k,h,_,_,_,rep,out,_,fixed⟩ := SpineFront.createCore_with_chords d (single p)
    start f [] [1] (single_legal p).1 rfl ds rfl ⟨rfl,pkt,read,rfl,rfl⟩ (by simp) (by simp)
  obtain ⟨_,_,_,sep,_⟩ := out.parts
  let s : Opening.Mem := ⟨fun i => if i.val = 0 then .ptr (u p) else
    if i.val = 9 then .ptr r else .nil,h ∪ f⟩
  refine ⟨d,r,k,u,h,f,s,rep,fixed true,⟨rfl,sep⟩,rfl,rfl,ds,?_⟩
  exact fun _ => ⟨[],rfl,by simp [DirStored10]⟩

end DCH.Unified.Merger.PhysMergerStep
