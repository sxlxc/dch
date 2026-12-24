module

public import DCH.Parametric.NavigationCut
public import DCH.Parametric.NavigationPublishSplit
import Mathlib.Tactic

/-! Native partition of a full resident. The two published directories are built
from the original linked child sequence, cut at its physical degree counter. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree.Sentinels.Symbolic.RecordKeys.NavigationPartition
open PointerMachine HeapFrame BTree BTree.Addressed.DirectoryMachine Merger.Physical.BridgeCode
open PageEditMachine (Kept Ref)
open PagePackMachine (Forest)
open NavigationChildren (Cell Spine RowsAt cells start)
open NavigationSpliceRepack (externalHeap localKept)
open NavigationPublishSplit (Mem Code available Published work footprint)
open Incremental.ResidentBase (emptyImage)
open scoped Classical

def select : Code := ops [.assignment (.copy 17 47),.read 46 4 17,.assignment (.copy 26 40)]
def program := Routine.seq 0 (NavigationCut.program.bank 2) (.seq 0 (select.code 0) NavigationPublishSplit.program)

theorem separated {h : Rows 6} {cs r d a v n ord nav}
    (state : NavigationRepack.Resident (externalHeap h cs) r d a v n ord nav) :
    ∀j∈cells cs,j∉r::d::a::nav ∧ j∉ord := by
  obtain ⟨_,rr,_⟩ := state.tip.field
  obtain ⟨_,_,dr,_,_,_⟩ := state.tip.descriptor
  obtain ⟨_,ar,_⟩ := state.base.header
  have live {j} (mem : j∈(Arena.clearedRows (externalHeap h cs) ord).keys) : j∈(externalHeap h cs).keys := by
    obtain ⟨row,rd⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp mem)
    exact Finmap.mem_of_lookup_eq_some (localKept _ ord _ _ rd)
  intro j hit
  have outside (k) (mem : k∈(externalHeap h cs).keys) : j≠k := fun eq => NavigationSpliceRepack.no_alias mem (eq ▸ hit)
  exact ⟨by simpa only [List.mem_cons,not_or] using
    And.intro (outside _ (live (Finmap.mem_of_lookup_eq_some rr))) (And.intro (outside _ (live (Finmap.mem_of_lookup_eq_some dr)))
    (And.intro (outside _ (live (Finmap.mem_of_lookup_eq_some ar))) (fun (m : j∈nav) => NavigationSpliceRepack.no_alias (live (state.nav.managed.live (List.mem_toFinset.mpr m))) hit))),
    fun m => NavigationSpliceRepack.no_alias (state.receipt.managed.live (List.mem_toFinset.mpr m)) hit⟩

theorem packable {α : Type} (child : α→ℕ) {h : Rows 6} (cs : List Cell) (r d a : ℕ) (ord nav : List ℕ)
    (es : List (RecordKeys.Item α)) (chain : RowsAt h cs) (free : ∀j∈cells cs,j∉r::d::a::nav ∧ j∉ord)
    (refs : List.Forall₂ (fun c e => Ref child (available h r d a ord nav) (.tip e) c.descriptor) cs es) :
    Forest child (available h r d a ord nav) (start cs) (es.map RecordKeys.Page.tip) := by
  have chain' := NavigationSpliceRepack.localized cs r d a ord nav chain free
  unfold available at refs ⊢
  rw [←NavigationSpliceRepack.projectedCore] at refs ⊢
  exact NavigationChildren.forest child cs es chain' refs

theorem partition_runs {α : Type} (child slot : α→ℕ) (s : Mem) (r d a : ℕ)
    (pre : List Cell) (c : Cell) (tail : List Cell) (fallbackL fallbackR : RecordKeys.Item α)
    (left right : List (RecordKeys.Item α)) (arityR : ℕ) (ord nav : List ℕ) {v n fb tag i j}
    (resident : NavigationRepack.Resident (externalHeap s.heap (pre++c::tail)) r d a v n ord nav)
    (spine : Spine s.heap (pre++c::tail)) (head : ∃ row,s.heap.lookup d=some row ∧ row 4=start (pre++c::tail))
    (dest : s.reg 45=.ptr r) (degree : s.reg 26=.scalar ((pre.length+1:ℕ):ℝ)) (rc : s.reg 48=.scalar (arityR:ℝ))
    (ln : left≠[]) (rn : right≠[])
    (ltip : Ref child (available (externalHeap s.heap (pre++c::tail)) r d a ord nav) (.tip fallbackL) i)
    (rtip : Ref child (available (externalHeap s.heap (pre++c::tail)) r d a ord nav) (.tip fallbackR) j)
    (leftRefs : List.Forall₂ (fun z e => Ref child (available (externalHeap s.heap (pre++c::tail)) r d a ord nav)
      (.tip e) z.descriptor) (pre++[c]) left)
    (rightRefs : List.Forall₂ (fun z e => Ref child (available (externalHeap s.heap (pre++c::tail)) r d a ord nav)
      (.tip e) z.descriptor) tail right)
    (bounds : ∀e∈left++right,NavigationBuildMachine.Bounds child slot fb tag (available (externalHeap s.heap (pre++c::tail)) r d a ord nav) e) :
    let sl := (RecordKeys.Store.pack fallbackL left (pre.length+1)).ret
    let sr := (RecordKeys.Store.pack fallbackR right arityR).ret
    let Nl := NavigationTraversal.count sl.dir
    let Nr := NavigationTraversal.count sr.dir
    ∃ t q e b ol nl or_ nr,program.Runs s t (6*pre.length+4*(ord.length+nav.length)+work left.length Nl+work right.length Nr+196)
        (s.size+17+footprint left.length Nl+footprint right.length Nr) ∧
      t.reg 1=.ptr d ∧ t.reg 2=.ptr e ∧ t.reg 47=.ptr r ∧ t.reg 45=.ptr q ∧ q≠r ∧
      Published child slot fb tag t.heap r d a v n ol nl sl (start (pre++[c])) ∧
      Published child slot fb tag t.heap q e b emptyImage 0 or_ nr sr (start tail) ∧
      Spine t.heap (pre++[c]) ∧ Spine t.heap tail ∧
      ol.length≤1+12*left.length ∧ or_.length≤1+12*right.length ∧ nl.length≤4+6*Nl ∧ nr.length≤4+6*Nr ∧
      t.size+ord.length+nav.length=s.size+4+ol.length+nl.length+or_.length+nr.length ∧
      Kept (available (externalHeap s.heap (pre++c::tail)) r d a ord nav) (available t.heap q e b or_ nr) := by
  let cs := pre++c::tail
  let ls := pre++[c]
  let inp := s.base (R:=47) (K:=2)
  obtain ⟨p,pr,pd⟩ := resident.tip.field
  have phys : s.heap.lookup r=some p := localKept _ (cells cs) _ _ (localKept _ ord _ _ pr)
  obtain ⟨m,cut,ms,_,lhs,rhs,rHead,destM,dm,gM,frame,rest⟩ := NavigationCut.split_runs inp pre c tail r d spine ⟨_,phys,pd⟩ head dest degree
  let x := m.extend (s.extra (R:=47) (K:=2))
  have actual := NavigationCut.program.bank_runs (s.extra (R:=47) (K:=2)) cut
  rw [Store.extend_base] at actual
  change externalHeap x.heap cs=externalHeap s.heap cs at rest
  have leftHd : start cs=start ls := by cases pre <;> rfl
  have old := separated resident
  have memCut : c.address∈cells cs := List.mem_map_of_mem (List.mem_append_right _ List.mem_cons_self)
  have nc := (old c.address memCut).1
  have nd : d≠c.address := fun eq => nc (by simp [eq])
  obtain ⟨row,dr,list⟩ := head
  have dx : x.heap.lookup d=some row := (frame d nd).trans dr
  let z := ((x.put 47 (start tail)).put 17 (start ls)).put 40 (.scalar ((pre.length+1:ℕ):ℝ))
  have prep : select.exec x=some z := by
    simp [select,ops,Script.exec,Atom.exec,Assignment.eval,Store.put,Function.update,z,show x.reg 17=start tail from rHead,
      show x.reg 46=.ptr d from dm,dx,list.trans leftHd,show x.reg 26=.scalar ((pre.length+1:ℕ):ℝ) from gM.trans degree]
  have local_ : NavigationRepack.Resident (externalHeap z.heap cs) r d a v n ord nav := rest ▸ resident
  have full_ := NavigationSpliceRepack.lift local_ (localKept z.heap (cells cs))
  have keep : Kept (available (externalHeap s.heap cs) r d a ord nav) (available z.heap r d a ord nav) := by
    rw [←rest];exact NavigationSpliceRepack.core_kept (NavigationSpliceRepack.hide (localKept z.heap (cells cs)) ord) r d a nav
  have splitCells : cells cs=cells ls++cells tail := by simp [cs,ls,cells,List.append_assoc]
  have leftFree (i) (mem : i∈cells ls) := old i (splitCells ▸ List.mem_append_left _ mem)
  have rightFree (i) (mem : i∈cells tail) := old i (splitCells ▸ List.mem_append_right _ mem)
  have lf := packable child ls r d a ord nav left lhs.chain leftFree (leftRefs.imp (fun _ _ h => h.mono keep))
  have rf := packable child tail r d a ord nav right rhs.chain rightFree (rightRefs.imp (fun _ _ h => h.mono keep))
  obtain ⟨t,q,e,b,ol,nl,or_,nr,pub,one,two,lp,rp,distinct,lstate,rstate,os,os',ns,ns',sz,survives,rows⟩ :=
    NavigationPublishSplit.publish_runs child slot z r d a fallbackL fallbackR left right (pre.length+1) arityR ord nav
      full_ ⟨_,dx,list.trans leftHd⟩ destM rfl rfl rfl rc ln rn (ltip.mono keep) (rtip.mono keep) lf rf
      (fun e mem => (bounds e (List.mem_append_left _ mem)).mono keep) (fun e mem => (bounds e (List.mem_append_right _ mem)).mono keep)
  have stable (b : Cell) (mem : b.address∈cells cs) (alive : b.address∈x.heap.keys) : t.heap.lookup b.address=x.heap.lookup b.address := by
    obtain ⟨raw,rd⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp alive)
    obtain ⟨sep,none⟩ := old _ mem
    simp only [List.mem_cons,not_or] at sep
    exact (rows _ raw sep.1 sep.2.1 sep.2.2.1 sep.2.2.2 (by rw [Arena.clearedRows_lookup,ite_eq_right none];exact rd)).trans rd.symm
  have spL : Spine t.heap ls := ⟨lhs.unique,lhs.chain.move (fun z m => stable z (splitCells ▸ List.mem_append_left _ (List.mem_map_of_mem m)) (lhs.chain.live m))⟩
  have spR : Spine t.heap tail := ⟨rhs.unique,rhs.chain.move (fun z m => stable z (splitCells ▸ List.mem_append_right _ (List.mem_map_of_mem m)) (rhs.chain.live m))⟩
  have all_ := Routine.seq_runs 0 actual (Routine.seq_runs 0 (select.sound 0 prep).1 pub)
  have zs : z.size=s.size := ms
  refine ⟨t,q,e,b,ol,nl,or_,nr,all_.mono ?_ ?_,one,two,lp,rp,distinct,lstate,rstate,spL,spR,os,os',ns,ns',zs ▸ sz,
    fun j row hit => survives _ _ (keep j row hit)⟩
  · change 6*pre.length+24+1+(6+1+(4*(ord.length+nav.length)+_+_+164))≤_;omega
  · change max s.size (max z.size (z.size+17+_+_))≤_;rw [zs];omega

/-- The physical degree determines both sublists, independently of where the
preceding child insertion occurred. -/
theorem at_degree_runs {α : Type} (child slot : α→ℕ) (s : Mem) (r d a : ℕ)
    (cs : List Cell) (entries : List (RecordKeys.Item α)) (left right : RecordKeys.Item α) (g atRight : ℕ)
    (ord nav : List ℕ) {v n fb tag i j}
    (resident : NavigationRepack.Resident (externalHeap s.heap cs) r d a v n ord nav)
    (spine : Spine s.heap cs) (head : ∃ row,s.heap.lookup d=some row ∧ row 4=start cs)
    (dest : s.reg 45=.ptr r) (degree : s.reg 26=.scalar (g:ℝ)) (rc : s.reg 48=.scalar (atRight:ℝ))
    (positive : 0<g) (interior : g<entries.length)
    (ltip : Ref child (available (externalHeap s.heap cs) r d a ord nav) (.tip left) i)
    (rtip : Ref child (available (externalHeap s.heap cs) r d a ord nav) (.tip right) j)
    (refs : List.Forall₂ (fun z e => Ref child (available (externalHeap s.heap cs) r d a ord nav)
      (.tip e) z.descriptor) cs entries)
    (bounds : ∀e∈entries,NavigationBuildMachine.Bounds child slot fb tag (available (externalHeap s.heap cs) r d a ord nav) e) :
    let sl := (RecordKeys.Store.pack left (entries.take g) g).ret
    let sr := (RecordKeys.Store.pack right (entries.drop g) atRight).ret
    let Nl := NavigationTraversal.count sl.dir
    let Nr := NavigationTraversal.count sr.dir
    ∃ t q e b ol nl or_ nr,program.Runs s t (6*g+4*(ord.length+nav.length)+work (entries.take g).length Nl+work (entries.drop g).length Nr+196)
        (s.size+17+footprint (entries.take g).length Nl+footprint (entries.drop g).length Nr) ∧
      t.reg 1=.ptr d ∧ t.reg 2=.ptr e ∧ t.reg 47=.ptr r ∧ t.reg 45=.ptr q ∧ q≠r ∧
      Published child slot fb tag t.heap r d a v n ol nl sl (start (cs.take g)) ∧
      Published child slot fb tag t.heap q e b emptyImage 0 or_ nr sr (start (cs.drop g)) ∧
      Spine t.heap (cs.take g) ∧ Spine t.heap (cs.drop g) ∧
      ol.length≤1+12*(entries.take g).length ∧ or_.length≤1+12*(entries.drop g).length ∧ nl.length≤4+6*Nl ∧ nr.length≤4+6*Nr ∧
      t.size+ord.length+nav.length=s.size+4+ol.length+nl.length+or_.length+nr.length ∧
      Kept (available (externalHeap s.heap cs) r d a ord nav) (available t.heap q e b or_ nr) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : g≠0)
  have inside : k<cs.length := refs.length_eq ▸ (by omega : k<entries.length)
  let pre := cs.take k
  let c := cs[k]
  let tail := cs.drop (k+1)
  have cut : cs.take (k+1)=pre++[c] := List.take_succ_eq_append_getElem inside
  have restore : pre++c::tail=cs := by
    change cs.take k++cs[k]::cs.drop (k+1)=cs
    rw [←List.drop_eq_getElem_cons inside,List.take_append_drop]
  have len : pre.length=k := by simp [pre,Nat.le_of_lt inside]
  have ln : entries.take (k+1)≠[] := by intro h;have := congrArg List.length h;simp [List.length_take,Nat.min_eq_left (Nat.le_of_lt interior)] at this
  have rn : entries.drop (k+1)≠[] := by intro h;have := congrArg List.length h;simp at this;omega
  have leftRefs := List.forall₂_take (k+1) refs
  rw [cut] at leftRefs
  have packed := partition_runs child slot s r d a pre c tail left right (entries.take (k+1)) (entries.drop (k+1)) atRight ord nav
    (restore ▸ resident) (restore ▸ spine) (restore ▸ head) dest (len ▸ degree) rc ln rn (restore ▸ ltip) (restore ▸ rtip)
    (restore ▸ leftRefs) (restore ▸ List.forall₂_drop (k+1) refs) (fun e mem => restore ▸ bounds e (by simpa using mem))
  rw [len,restore,←cut] at packed
  obtain ⟨t,q,e,b,ol,nl,or_,nr,run,rest⟩ := packed
  exact ⟨t,q,e,b,ol,nl,or_,nr,run.mono (by simp only [Nat.succ_eq_add_one];omega) le_rfl,rest⟩

end DCH.IntervalTree.Sentinels.Symbolic.RecordKeys.NavigationPartition
