module

public import DCH.Parametric.NavigationRoute
import Mathlib.Tactic

/-! A complete key-directed resident repair when a child splits and both
halves fit in the parent. The native routine obtains the target, old arity and
durable list from the resident itself. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree.Sentinels.Symbolic.RecordKeys.NavigationKeyInsert
open PointerMachine HeapFrame BTree BTree.Addressed.DirectoryMachine Merger.Physical.BridgeCode
open PageEditMachine (Ref)
open PageKeyMachine (Width CutAt)
open NavigationChildren (Cell Spine cells start)
open NavigationSpliceRepack (externalHeap)
open NavigationCommit (core)
open NavigationRoute (Mem port)
open NavigationRepairFocus (prior following)
open scoped Classical

abbrev Small := NavigationSpliceRepack.Mem
abbrev Code := Script 47 6
def arity : Code := ops [.read 45 1 37,.read 37 3 38,.read 38 1 40,.assignment (.constant 1 41),.assignment (.arithmetic .add 40 41 40)]
def repair := Routine.seq 0 (arity.code 0) NavigationSpliceRepack.program
def program := Routine.seq (port 44) NavigationRoute.program (RegisterMap.program repair (Fin.natAddEmb Width))
def narrow (s : Mem) : Small := RegisterMap.gather (Fin.natAddEmb Width) s

set_option maxRecDepth 6000 in
theorem insert_runs {α β : Type} (addr slot : α→ℕ) (parent parentSlot : β→ℕ)
    (s : Mem) (node : β) (x : Key) (st : RecordKeys.Store α) (degree : ℕ)
    (left right : RecordKeys.Item α) (ld rd : ℕ) (pre : List Cell) (c : Cell) (post : List Cell) (ordinary history : List ℕ)
    {fb tag a d v n arg side lo hi}
    (good : fb.Valid tag) (valid : ∀z∈x.origin,z.Valid tag) (key : CutAt (Arena.project s.heap) fb arg (.key x))
    (query : s.reg (port 0)=.ptr arg) (dest : s.reg (port 45)=.ptr (parent node)) (first : s.reg (port 1)=.ptr ld) (second : s.reg (port 2)=.ptr rd)
    (resident : NavigationRepack.Resident (externalHeap s.heap (pre++c::post)) (parent node) d a v n ordinary history)
    (spine : Spine s.heap (pre++c::post)) (before : ∀q∈pre,q.descriptor≠c.descriptor)
    (head : ∃ row,s.heap.lookup d=some row ∧ row 4=start (pre++c::post))
    (page : ∃ row,s.heap.lookup (parent node)=some row ∧ row 1=.ptr a)
    (extent : ∃ row,s.heap.lookup a=some row ∧ row 3=.ptr side)
    (nav : NavigationSidecar.At addr slot fb tag (Arena.project s.heap) st side lo hi)
    (child : HierarchySeekMachine.Held (Arena.project s.heap) (addr (st.dir.seek x []).ret.1.entry.data) 3 (.ptr c.descriptor))
    (room : st.arity<2*degree)
    (refs : List.Forall₂ (fun j e => Ref addr (core (Arena.clearedRows (externalHeap s.heap (pre++c::post)) ordinary) (parent node) d a history)
      (.tip e) j) (pre.map Cell.descriptor++ld::rd::post.map Cell.descriptor)
      (prior (st.dir.seek x []).ret.1.path++left::right::following (st.dir.seek x []).ret.1.path))
    (fallback : Ref addr (core (Arena.clearedRows (externalHeap s.heap (pre++c::post)) ordinary) (parent node) d a history) (.tip left) ld)
    (bounds : ∀e∈(prior (st.dir.seek x []).ret.1.path++left::right::following (st.dir.seek x []).ret.1.path),
      NavigationBuildMachine.Bounds addr slot fb tag (core (Arena.clearedRows (externalHeap s.heap (pre++c::post)) ordinary) (parent node) d a history) e) :
    let site := (st.dir.seek x []).ret.1
    let entries := prior site.path++left::right::following site.path
    ∃ u g ord next side' low high root out,(st.repair degree site (.two left right)).ret=.one out ∧
      program.Runs s u ((NavigationCompare.clock+11)*PageSeekMachine.visits x st.dir+9*pre.length+
          4*ordinary.length+18*(600*entries.length+14)+4*history.length+18*(236*NavigationTraversal.count out.dir+117)+132)
        (max (s.size+1) (s.size+1-ordinary.length+1+12*entries.length+5+6*NavigationTraversal.count out.dir)) ∧
      g∉s.heap.keys ∧ Spine u.heap (pre++⟨c.address,ld⟩::⟨g,rd⟩::post) ∧
      (∃ row,u.heap.lookup d=some row ∧ row 4=start (pre++⟨c.address,ld⟩::⟨g,rd⟩::post)) ∧
      NavigationRepack.Resident (externalHeap u.heap (pre++⟨c.address,ld⟩::⟨g,rd⟩::post)) (parent node) d a v n ord next ∧
      NavigationRenewal.Source addr slot parent fb tag u.heap node out a root next ∧ NavigationSidecar.At addr slot fb tag (Arena.project u.heap) out side' low high ∧
      NavigationBuildMachine.Bounds parent (Function.update parentSlot node low) fb tag (Arena.project u.heap) (PageResidentMachine.item node out.dir) ∧
      HierarchySeekMachine.Held (Arena.project u.heap) a 3 (.ptr side') ∧
      ord.length≤1+12*entries.length ∧ next.length≤4+6*NavigationTraversal.count out.dir ∧
      u.size+ordinary.length+history.length=s.size+1+ord.length+next.length ∧
      core (Arena.clearedRows (externalHeap u.heap (pre++⟨c.address,ld⟩::⟨g,rd⟩::post)) ord) (parent node) d a next=
        core (Arena.clearedRows (externalHeap s.heap (pre++c::post)) ordinary) (parent node) d a history := by
  let site := (st.dir.seek x []).ret.1
  let es := prior site.path++left::right::following site.path
  let out := (RecordKeys.Store.pack left es (st.arity+1)).ret
  let N := NavigationTraversal.count out.dir
  obtain ⟨p,pr,pointer⟩ := page
  obtain ⟨h,hr,link⟩ := extent
  have parent_ : HierarchySeekMachine.Held (Arena.project s.heap) (parent node) 1 (.ptr a) :=
    ⟨Arena.dataFields p,by simp [Arena.project_lookup,pr],pointer⟩
  have root_ : HierarchySeekMachine.Held (Arena.project s.heap) a 3 (.ptr side) := ⟨Arena.dataFields h,by simp [Arena.project_lookup,hr],link⟩
  obtain ⟨m,search,mh,target,pass⟩ := NavigationRoute.route_runs addr slot x st s good valid key query dest parent_ root_ nav child
  let b := narrow m
  have bh : b.heap=s.heap := mh
  have hold (j : Fin 47) (mem : j∈([1,2,40,45] : List (Fin 47))) : b.reg j=s.reg (port j) := pass j mem
  obtain ⟨_,_,_,sideread,_,_,_,_,_,_⟩ := nav.get
  have physical : ∃v,s.heap.lookup side=some v ∧ v 1=.scalar (st.arity:ℝ) := by
    rw [Arena.project_lookup] at sideread
    cases rs : s.heap.lookup side with
    | none => simp [rs] at sideread
    | some v => exact ⟨v,rfl,by simp only [rs,Option.map_some,Option.some.injEq] at sideread;exact congrFun sideread 1⟩
  obtain ⟨data,atSide,count⟩ := physical
  let k := ((((b.put 37 (.ptr a)).put 38 (.ptr side)).put 40 (.scalar (st.arity:ℝ))).put 41 (.scalar 1)).put 40 (.scalar ((st.arity+1:ℕ):ℝ))
  have prep : arity.exec b=some k := by
    simp [arity,ops,Script.exec,Atom.exec,Assignment.eval,Arithmetic.eval,Store.put,Function.update,k,(hold 45 (by simp)).trans dest,
      bh,pr,pointer,hr,link,atSide,count]
  have kh : k.heap=s.heap := bh
  have ne : es≠[] := by simp [es]
  obtain ⟨v',g,ord,next,side',low,high,root,write,_,fresh,spine_,lst,state,source,route,cached,published,sz₁,sz₂,sz,fixed⟩ :=
    NavigationSpliceRepack.splice_repack_runs addr slot parent parentSlot k node left es (st.arity+1) pre c post ld rd ordinary history
      (kh ▸ resident) (kh ▸ spine) before (kh ▸ head) ((hold 45 (by simp)).trans dest) target ((hold 1 (by simp)).trans first)
      ((hold 2 (by simp)).trans second) rfl ne (kh ▸ fallback) (kh ▸ refs) (kh ▸ bounds)
  have write_ := Routine.seq_runs 0 (arity.sound 0 prep).1 write
  let u := RegisterMap.store (Fin.natAddEmb Width) m.reg v'
  have bank := RegisterMap.runs repair (Fin.natAddEmb Width) m.reg write_
  rw [show RegisterMap.store (Fin.natAddEmb Width) m.reg b=m from RegisterMap.store_gather ..] at bank
  have all_ := Routine.seq_runs (port 44) search bank
  have bs : b.size=s.size := congrArg (fun hh : HeapFrame.Rows 6 => hh.keys.card) bh
  have ks : k.size=s.size := bs
  refine ⟨u,g,ord,next,side',low,high,root,out,NavigationRepairFocus.fits degree st site left right room,all_.mono ?_ ?_,
    kh ▸ fresh,spine_,lst,state,source,route,cached,published,sz₁,sz₂,?_,kh ▸ fixed⟩
  · change (NavigationCompare.clock+11)*PageSeekMachine.visits x st.dir+30+1+
      (10+1+(9*pre.length+4*ordinary.length+18*(600*es.length+14)+4*history.length+18*(236*N+117)+90))≤
      (NavigationCompare.clock+11)*PageSeekMachine.visits x st.dir+9*pre.length+4*ordinary.length+18*(600*es.length+14)+4*history.length+18*(236*N+117)+132;omega
  · change max s.size (max b.size (max (k.size+1) (k.size+1-ordinary.length+1+12*es.length+5+6*N)))≤
      max (s.size+1) (s.size+1-ordinary.length+1+12*es.length+5+6*N);omega
  · change v'.size+ordinary.length+history.length=s.size+1+ord.length+next.length;omega

end DCH.IntervalTree.Sentinels.Symbolic.RecordKeys.NavigationKeyInsert
