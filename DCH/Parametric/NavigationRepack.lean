module

public import DCH.Parametric.NavigationPageArena
import Mathlib.Tactic

/-! Repeatable full resident repacking. The parent descriptor and the secondary
header independently track ordinary and historical routing allocations. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree.Sentinels.Symbolic.RecordKeys.NavigationRepack
open PointerMachine HeapFrame Arena BTree BTree.Addressed.DirectoryMachine Merger.Physical.BridgeCode
open PageEditMachine (Kept Ref)
open PageCollectMachine (items)
open PagePackMachine (Forest)
open NavigationCommit (ParentTip core higher)
open NavigationRetirement (Owned Foreign)
open Incremental.ResidentBase (Image)
open scoped Classical

abbrev Mem := NavigationCommit.Mem
def program := Routine.seq 0 NavigationPageArena.program NavigationCommit.program

/-- Every object required after retiring ordinary forks lives outside
their ownership list. The list head itself is in the stable parent descriptor. -/
structure Resident (h : Rows 6) (r d a : ℕ) (v : Image) (n : ℕ) (ordinary history : List ℕ) : Prop where
  receipt : Owned h d ordinary
  base : Parametric.SecondaryHeader.At (Arena.clearedRows h ordinary) r a v n
  nav : Owned (Arena.clearedRows h ordinary) a history
  external : Foreign history r a v
  tip : ParentTip (Arena.clearedRows h ordinary) r d a history v

private theorem liftRow {h : Rows F} {xs j r} (rd : (Arena.clearedRows h xs).lookup j=some r) :
    j∉xs ∧ h.lookup j=some r := by
  rw [Arena.clearedRows_lookup] at rd;split at rd <;> simp_all

private theorem trim {h k : Rows 4} (xs : List ℕ) (keep : Kept h k) : Kept (Arena.clearedRows h xs) (Arena.clearedRows k xs) := by
  intro j row rd;obtain ⟨no,hit⟩ := liftRow rd
  rw [Arena.clearedRows_lookup,ite_eq_right no];exact keep _ _ hit

private theorem project_clear (h : Rows 6) (xs : List ℕ) : Arena.project (F:=4) (Arena.clearedRows h xs)=Arena.clearedRows (Arena.project h) xs := by
  apply Finmap.ext_lookup;intro i
  simp only [Arena.project_lookup,Arena.clearedRows_lookup]
  by_cases hi : i∈xs <;> simp [hi]

theorem core_clear (h : Rows 6) (r d a : ℕ) (old xs : List ℕ) :
    core (Arena.clearedRows h xs) r d a old=Arena.clearedRows (core h r d a old) xs := by
  rw [NavigationPageArena.flat,NavigationPageArena.flat,project_clear]
  apply Finmap.ext_lookup;intro i
  simp only [Arena.clearedRows_lookup]
  split <;> split <;> simp_all

theorem repack_preserving_runs {α β : Type} (child childSlot : α→ℕ) (parent parentSlot : β→ℕ)
    (s : Mem) (node : β) (fallback : RecordKeys.Item α) (xs : List (RecordKeys.Item α)) (arity : ℕ)
    (ordinary history : List ℕ) {fb tag a d v n i w}
    (resident : Resident s.heap (parent node) d a v n ordinary history)
    (head : s.reg 17=w) (whenEmpty : xs=[] → s.reg 14=.ptr i)
    (dest : s.reg 45=.ptr (parent node)) (count : s.reg 40=.scalar (arity:ℝ))
    (saved : Ref child (core (Arena.clearedRows s.heap ordinary) (parent node) d a history) (.tip fallback) i)
    (stream : Forest child (core (Arena.clearedRows s.heap ordinary) (parent node) d a history) w (xs.map RecordKeys.Page.tip))
    (bounds : ∀ e∈(if xs=[] then [fallback] else xs),NavigationBuildMachine.Bounds child childSlot fb tag
      (core (Arena.clearedRows s.heap ordinary) (parent node) d a history) e) :
    let store := (RecordKeys.Store.pack fallback xs arity).ret
    let N := NavigationTraversal.count store.dir
    ∃ u ord nav side lo hi root,program.Runs s u
      (4*ordinary.length+18*(600*xs.length+14)+4*history.length+18*(236*N+117)+57)
      (max s.size (s.size-ordinary.length+1+12*xs.length+5+6*N)) ∧
      u.reg 0=.ptr lo ∧ u.reg 21=.ptr hi ∧ u.reg 22=.ptr side ∧ u.reg 45=.ptr (parent node) ∧
      Resident u.heap (parent node) d a v n ord nav ∧
      NavigationRenewal.Source child childSlot parent fb tag u.heap node store a root nav ∧
      NavigationSidecar.At child childSlot fb tag (Arena.project u.heap) store side lo hi ∧
      NavigationBuildMachine.Bounds parent (Function.update parentSlot node lo) fb tag (Arena.project u.heap) (PageResidentMachine.item node store.dir) ∧
      HierarchySeekMachine.Held (Arena.project u.heap) a 3 (.ptr side) ∧
      ord.length≤1+12*xs.length ∧ nav.length≤4+6*N ∧
      u.size+ordinary.length+history.length=s.size+ord.length+nav.length ∧
      core (Arena.clearedRows u.heap ord) (parent node) d a nav=core (Arena.clearedRows s.heap ordinary) (parent node) d a history ∧
      (∀j row,j≠parent node → j≠d → j≠a → j∉history → (Arena.clearedRows s.heap ordinary).lookup j=some row → u.heap.lookup j=some row) ∧
      (∀j∈(Arena.clearedRows s.heap ordinary).keys,j∉ord ∧ j∉nav) ∧
      ((u.heap.lookup d).map (fun row => row 4))=((s.heap.lookup d).map (fun row => row 4)) ∧
      higher u.heap (parent node)=higher s.heap (parent node) := by
  let r := parent node
  let h₀ := Arena.clearedRows s.heap ordinary
  let store := (RecordKeys.Store.pack fallback xs arity).ret
  let N := NavigationTraversal.count store.dir
  obtain ⟨page,pageRead,descPort⟩ := resident.tip.field
  obtain ⟨descriptor,term,dRead,branch,empty,termRead⟩ := resident.tip.descriptor
  obtain ⟨header,hRead,_⟩ := resident.base.header
  have dLive : d∈h₀.keys := Finmap.mem_of_lookup_eq_some dRead
  have rLive : r∈h₀.keys := Finmap.mem_of_lookup_eq_some pageRead
  have aLive : a∈h₀.keys := Finmap.mem_of_lookup_eq_some hRead
  have navLive {j} (hit : j∈history) : j∈h₀.keys := resident.nav.managed.live (List.mem_toFinset.mpr hit)
  have live : (r::d::a::history).toFinset⊆h₀.keys := by
    intro j hit;simp only [List.mem_toFinset,List.mem_cons] at hit
    rcases hit with rfl|rfl|rfl|mem
    · exact rLive
    · exact dLive
    · exact aLive
    · exact navLive mem
  obtain ⟨t,ord,new,pack,newPtr,dest',count',numeric,ordinaryOut,keys,ordCap,sz,frame,desc,restore⟩ :=
    NavigationPageArena.renew_runs child s fallback xs arity r d a history ordinary resident.receipt (liftRow dRead).1
      ⟨page,(liftRow pageRead).2,descPort⟩ dest live saved stream head whenEmpty
  have whole : Kept (Arena.project h₀) (Arena.project t.heap) := by
    intro j row rd;rw [←restore] at rd;exact (liftRow rd).2
  have grow : Kept (core h₀ r d a history) (core t.heap r d a history) := by
    rw [NavigationPageArena.flat,NavigationPageArena.flat];exact trim _ whole
  have stay (j) (ne : j≠d) (mem : j∈h₀.keys) : t.heap.lookup j=h₀.lookup j := by
    obtain ⟨row,hit⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp mem)
    exact (frame j row ne hit).trans hit.symm
  have noord {j} (mem : j∈h₀.keys) : j∉ord := fun hit => (Finset.mem_sdiff.mp (keys ▸ List.mem_toFinset.mpr hit)).2 mem
  have base := NavigationRetirement.base_move resident.base (stay _ resident.tip.distinct.symm rLive)
    (stay _ resident.tip.external.1.symm aLive) (fun j mem => stay j (fun eq => resident.tip.external.2.2 (eq ▸ mem)) (resident.base.state.live mem))
  have old := resident.nav.move (stay _ resident.tip.external.1.symm aLive)
    (fun j mem => stay _ (fun eq => resident.tip.external.2.1 (eq ▸ mem)) (navLive mem))
  obtain ⟨data,rd,fields,meta4⟩ := desc descriptor dRead
  have ttip : ParentTip t.heap r d a history v :=
    ⟨⟨_,(stay _ resident.tip.distinct.symm rLive).trans pageRead,descPort⟩,
      ⟨_,term,rd,(congrFun fields 2).trans branch,(congrFun fields 3).trans empty,grow _ _ termRead⟩,
      resident.tip.distinct,resident.tip.external⟩
  have entries (e) (mem : e∈items store.dir) :=
    (bounds e (by rwa [NavigationCanonical.pack_items] at mem)).mono grow
  obtain ⟨u,nav,side,lo,hi,root,commit,left,right,sidePtr,resPtr,newNav,cached,atSide,owned,geometry,external,source,
    tip,newNavKeys,navCap,endSize,_,other,kernel,highPage,highD⟩ :=
    NavigationCommit.commit_runs child childSlot parent parentSlot t node store history base old resident.external dest' newPtr
      (count'.trans count) ttip numeric (NavigationCanonical.pack ..) entries
  have fixed : core (Arena.clearedRows u.heap ord) r d a nav=core h₀ r d a history := by
    rw [core_clear,kernel,←core_clear,NavigationPageArena.flat,project_clear,restore,←NavigationPageArena.flat]
  have unique (j) (mem : j∈ord) : j∉h₀.keys := (Finset.mem_sdiff.mp (keys ▸ List.mem_toFinset.mpr mem)).2
  have keptOrd : Managed u.heap ord := NavigationRetirement.Managed.move ordinaryOut.managed (fun j mem =>
    other j (fun e => unique j mem (e ▸ aLive)) (fun e => unique j mem (e ▸ rLive)) (fun e => unique j mem (e ▸ dLive))
      (fun h => unique j mem (navLive h)) (ordinaryOut.managed.live (List.mem_toFinset.mpr mem)))
  obtain ⟨inDesc,ir,front_⟩ := ordinaryOut.head
  obtain ⟨outDesc,newTerm,od,_,_,_⟩ := tip.descriptor
  have links : (fun j : Fin 4 => outDesc (Fin.natAdd 2 j))=(fun j : Fin 4 => inDesc (Fin.natAdd 2 j)) := by simpa [NavigationCommit.tail,od,ir] using highD
  have receipt_ : Owned u.heap d ord := ⟨keptOrd,_,od,(congrFun links 3).trans front_⟩
  have visible (j) (no : j∉ord) : (Arena.clearedRows u.heap ord).lookup j=u.heap.lookup j := by rw [Arena.clearedRows_lookup,ite_eq_right no]
  have geometric := NavigationRetirement.base_move geometry (visible _ (noord rLive)) (visible _ (noord aLive))
    (fun j h => visible j (noord (resident.base.state.live h)))
  have newOwner : Owned (Arena.clearedRows u.heap ord) a nav := owned.move (visible _ (noord aLive)) (fun j mem =>
    visible j (fun hit => (Finset.mem_sdiff.mp (newNavKeys ▸ List.mem_toFinset.mpr mem)).2 (ordinaryOut.managed.live (List.mem_toFinset.mpr hit))))
  obtain ⟨outPage,output,edge⟩ := tip.field
  have sameRow : inDesc=data := Option.some.inj (ir.symm.trans rd)
  have branch' : outDesc 2=.ptr term := (congrFun links 0).trans (sameRow ▸ ((congrFun fields 2).trans branch))
  have empty' : outDesc 3=.nil := (congrFun links 1).trans (sameRow ▸ ((congrFun fields 3).trans empty))
  have typed : ParentTip (Arena.clearedRows u.heap ord) r d a nav v :=
    ⟨⟨_,(visible _ (noord rLive)).trans output,edge⟩,
      ⟨outDesc,term,(visible _ (noord dLive)).trans od,branch',empty',fixed ▸ termRead⟩,
      tip.distinct,tip.external⟩
  have walk := Routine.seq_runs 0 pack commit
  refine ⟨u,ord,nav,side,lo,hi,root,walk.mono ?_ ?_,left,right,sidePtr,resPtr,
    ⟨receipt_,geometric,newOwner,external,typed⟩,source,newNav,cached,atSide,ordCap,navCap,?_,fixed,?_,?_,?_,?_⟩
  · change 4*ordinary.length+18*(600*xs.length+14)+12+1+(18*(236*N+117)+4*history.length+44)≤
      4*ordinary.length+18*(600*xs.length+14)+4*history.length+18*(236*N+117)+57;omega
  · change max (max (s.size-ordinary.length+1+12*xs.length) s.size) (t.size+5+6*N)≤
      max s.size (s.size-ordinary.length+1+12*xs.length+5+6*N)
    omega
  · omega
  · intro j row nr nd na no hit
    have stays := frame j row nd hit
    exact (other _ na nr nd no (Finmap.mem_of_lookup_eq_some stays)).trans stays
  · intro j live_
    refine ⟨noord live_,fun mem => ?_⟩
    have absent := (Finset.mem_sdiff.mp (newNavKeys ▸ List.mem_toFinset.mpr mem)).2
    by_cases eq : j=d
    · subst j;exact absent (Finmap.mem_of_lookup_eq_some rd)
    · obtain ⟨row,hit⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp live_)
      exact absent (Finmap.mem_of_lookup_eq_some (frame _ _ eq hit))
  · rw [od,(liftRow dRead).2];apply congrArg some
    exact (congrFun links 2).trans (sameRow ▸ meta4)
  · have unchanged := stay r resident.tip.distinct.symm rLive
    have old_ : h₀.lookup r=s.heap.lookup r := (liftRow pageRead).2.trans pageRead.symm |>.symm
    exact highPage.trans (congrArg (Option.map (Arena.linkFields (F:=4))) (unchanged.trans old_))

theorem repack_runs {α β : Type} (child childSlot : α→ℕ) (parent parentSlot : β→ℕ)
    (s : Mem) (node : β) (fallback : RecordKeys.Item α) (xs : List (RecordKeys.Item α)) (arity : ℕ)
    (ordinary history : List ℕ) {fb tag a d v n i w}
    (resident : Resident s.heap (parent node) d a v n ordinary history)
    (head : s.reg 17=w) (whenEmpty : xs=[] → s.reg 14=.ptr i)
    (dest : s.reg 45=.ptr (parent node)) (count : s.reg 40=.scalar (arity:ℝ))
    (saved : Ref child (core (Arena.clearedRows s.heap ordinary) (parent node) d a history) (.tip fallback) i)
    (stream : Forest child (core (Arena.clearedRows s.heap ordinary) (parent node) d a history) w (xs.map RecordKeys.Page.tip))
    (bounds : ∀ e∈(if xs=[] then [fallback] else xs),NavigationBuildMachine.Bounds child childSlot fb tag
      (core (Arena.clearedRows s.heap ordinary) (parent node) d a history) e) :
    let store := (RecordKeys.Store.pack fallback xs arity).ret
    let N := NavigationTraversal.count store.dir
    ∃ u ord nav side lo hi root,program.Runs s u
      (4*ordinary.length+18*(600*xs.length+14)+4*history.length+18*(236*N+117)+57)
      (max s.size (s.size-ordinary.length+1+12*xs.length+5+6*N)) ∧
      u.reg 0=.ptr lo ∧ u.reg 21=.ptr hi ∧ u.reg 22=.ptr side ∧ u.reg 45=.ptr (parent node) ∧
      Resident u.heap (parent node) d a v n ord nav ∧
      NavigationRenewal.Source child childSlot parent fb tag u.heap node store a root nav ∧
      NavigationSidecar.At child childSlot fb tag (Arena.project u.heap) store side lo hi ∧
      NavigationBuildMachine.Bounds parent (Function.update parentSlot node lo) fb tag (Arena.project u.heap) (PageResidentMachine.item node store.dir) ∧
      HierarchySeekMachine.Held (Arena.project u.heap) a 3 (.ptr side) ∧
      ord.length≤1+12*xs.length ∧ nav.length≤4+6*N ∧
      u.size+ordinary.length+history.length=s.size+ord.length+nav.length ∧
      core (Arena.clearedRows u.heap ord) (parent node) d a nav=core (Arena.clearedRows s.heap ordinary) (parent node) d a history ∧
      (∀j row,j≠parent node → j≠d → j≠a → j∉history → (Arena.clearedRows s.heap ordinary).lookup j=some row → u.heap.lookup j=some row) ∧
      (∀j∈(Arena.clearedRows s.heap ordinary).keys,j∉ord ∧ j∉nav) ∧
      ((u.heap.lookup d).map (fun row => row 4))=((s.heap.lookup d).map (fun row => row 4)) := by
  obtain ⟨u,ord,nav,side,lo,hi,root,run,w,x,y,z,post,src,at_,bound,ptr,cap,limit,size,
    same,keep,apart,cell,_⟩ := repack_preserving_runs child childSlot parent parentSlot s node
      fallback xs arity ordinary history resident head whenEmpty dest count saved stream bounds
  exact ⟨u,ord,nav,side,lo,hi,root,run,w,x,y,z,post,src,at_,bound,ptr,cap,limit,size,same,keep,apart,cell⟩

end DCH.IntervalTree.Sentinels.Symbolic.RecordKeys.NavigationRepack
