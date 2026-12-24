module

public import DCH.Parametric.NavigationRenewal
import Mathlib.Tactic

/-! In-place publication of an edited page at its resident's stable address.
The parent descriptor retains its address and terminal. Its numeric
extreme pointers and the resident's query root are actual heap writes. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree.Sentinels.Symbolic.RecordKeys.NavigationCommit
open PointerMachine HeapFrame Arena BTree BTree.Addressed.DirectoryMachine Merger.Physical.BridgeCode
open PageEditMachine (Ref Kept keyRow descRow)
open PageCollectMachine (Indexed items)
open NavigationRetirement (Owned Foreign)
open NavigationRenewal (sourceRows Source)
open Incremental.ResidentBase (Image)
open scoped Classical

abbrev Mem := NavigationRenewal.Mem
abbrev Code := Script 47 6

def higher (h : Rows 6) (j : ℕ) := (h.lookup j).map (Arena.linkFields (F:=4))

def tail (h : Rows 6) (j : ℕ) := (h.lookup j).map (fun row k => row (Fin.natAdd 2 (k : Fin 4)))

def core (h : Rows 6) (r d a : ℕ) (old : List ℕ) := Arena.clearedRows (sourceRows h a old) [r,d]

/-- A durable parent tip and its private, mutable descriptor. All other
low/high information resides on the independent child pages. -/
structure ParentTip (h : Rows 6) (r d a : ℕ) (old : List ℕ) (v : Image) : Prop where
  field : ∃ page,h.lookup r=some page ∧ page 3=.ptr d
  descriptor : ∃ row i,h.lookup d=some row ∧ row 2=.ptr i ∧ row 3=.nil ∧
    (core h r d a old).lookup i=some (BTree.Addressed.DirectoryMachine.row .nil .nil (.ptr r) .nil)
  distinct : d≠r
  external : d≠a ∧ d∉old ∧ d∉v.rows

def repoint : Code := ops [.read 0 0 4,.read 0 1 5,.read 0 2 6,.read 45 3 7,.write 7 0 4,.write 7 1 5,.write 45 0 6]

private theorem data_lookup {h : Rows 6} {i row} (hit : (Arena.project (F:=4) h).lookup i=some row) :
    ∃ data,h.lookup i=some data ∧ Arena.dataFields data=row := by
  rw [Arena.project_lookup] at hit
  cases rd : h.lookup i with
  | none => simp [rd] at hit
  | some data => exact ⟨data,rfl,by simpa [rd] using hit⟩

private theorem unprune {F} (h : Rows F) (xs : List ℕ) {i r} (rd : (Arena.clearedRows h xs).lookup i=some r) :
    i∉xs ∧ h.lookup i=some r := by
  rw [Arena.clearedRows_lookup] at rd
  split at rd <;> simp_all

theorem repoint_runs {α β : Type} (child childSlot : α→ℕ) (parent : β→ℕ)
    (s : Mem) (node : β) (store : RecordKeys.Store α) (old : List ℕ) {fb tag a image history d new}
    (base : Parametric.SecondaryHeader.At s.heap (parent node) a image history) (owned : Owned s.heap a old)
    (private_ : Foreign old (parent node) a image) (dest : s.reg 45=.ptr (parent node)) (ptr : s.reg 0=.ptr new)
    (tip : ParentTip s.heap (parent node) d a old image)
    (page : Ref child (core s.heap (parent node) d a old) store.dir new)
    (canonical : NavigationTraversal.Canonical store.dir)
    (children : ∀e∈items store.dir,NavigationBuildMachine.Bounds child childSlot fb tag (core s.heap (parent node) d a old) e) :
    ∃ t root,(repoint.code 0).Runs s t 14 s.size ∧ t.size=s.size ∧ t.heap.keys=s.heap.keys ∧
      t.reg 45=s.reg 45 ∧ t.reg 40=s.reg 40 ∧ Source child childSlot parent fb tag t.heap node store a root old ∧
      Parametric.SecondaryHeader.At t.heap (parent node) a image history ∧ Owned t.heap a old ∧ ParentTip t.heap (parent node) d a old image ∧
      (∀i,i≠parent node → i≠d → t.heap.lookup i=s.heap.lookup i) ∧ core t.heap (parent node) d a old=core s.heap (parent node) d a old ∧
      higher t.heap (parent node)=higher s.heap (parent node) ∧ tail t.heap d=tail s.heap d := by
  let r := parent node
  obtain ⟨lo,hi,root,fresh,low,high,numeric⟩ := page.read
  obtain ⟨basePage,pR,vert,ct⟩ := base.ports
  obtain ⟨hdr,pR',link⟩ := tip.field
  have hp : hdr=basePage := Option.some.inj (pR'.symm.trans pR)
  subst hdr
  obtain ⟨data,i,td,branch,empty,entry⟩ := tip.descriptor
  obtain ⟨input,rd,shape⟩ := data_lookup (unprune _ _ (unprune _ _ fresh).2).2
  have fl : input 0=.ptr lo := congrFun shape 0
  have fr : input 1=.ptr hi := congrFun shape 1
  have ft : input 2=.ptr root := congrFun shape 2
  let patched := Function.update (Function.update data 0 (.ptr lo)) 1 (.ptr hi)
  let published := Function.update basePage 0 (.ptr root)
  let h := (s.heap.insert d patched).insert r published
  let v := (((s.put 4 (.ptr lo)).put 5 (.ptr hi)).put 6 (.ptr root)).put 7 (.ptr d)
  let t : Mem := ⟨v.reg,h⟩
  have outPage : h.lookup r=some published := Finmap.lookup_insert _
  have outDesc : h.lookup d=some patched := (Finmap.lookup_insert_of_ne _ tip.distinct).trans (Finmap.lookup_insert _)
  have other (j) (one : j≠r) (two : j≠d) : h.lookup j=s.heap.lookup j :=
    (Finmap.lookup_insert_of_ne _ one).trans (Finmap.lookup_insert_of_ne _ two)
  have ev : repoint.exec s=some t := by
    simp [repoint,ops,Script.exec,Atom.exec,Store.put,Function.update,ptr,rd,fl,fr,ft,dest,pR,link,td,
      Finmap.lookup_insert_of_ne _ tip.distinct.symm,published,patched,h,v,t,r]
  obtain ⟨run,sz⟩ := repoint.sound 0 ev
  have keys : h.keys=s.heap.keys := by
    ext j
    by_cases ep : j=r
    · subst j;simp [Finmap.mem_keys,Finmap.mem_of_lookup_eq_some outPage,Finmap.mem_of_lookup_eq_some pR,r]
    · by_cases ed : j=d
      · subst j;simp [Finmap.mem_keys,Finmap.mem_of_lookup_eq_some outDesc,Finmap.mem_of_lookup_eq_some td]
      · simp only [Finmap.mem_keys,← Finmap.lookup_isSome,other j ep ed]
  have sameCore : core h r d a old=core s.heap r d a old := by
    apply Finmap.ext_lookup;intro j
    simp only [core,sourceRows,Arena.clearedRows_lookup,Arena.project_lookup]
    by_cases er : j=r <;> by_cases ed : j=d <;> simp [er,ed,other]
  have keep : Kept (core s.heap r d a old) (sourceRows h a old) := by
    intro j row rd
    rw [←sameCore] at rd
    exact (unprune _ _ rd).2
  have keepFull (j row) (rd : (sourceRows h a old).lookup j=some row) : (Arena.project h).lookup j=some row := (unprune _ _ rd).2
  have exposed (j) (na : j≠a) (no : j∉old) : (sourceRows h a old).lookup j=(Arena.project (F:=4) h).lookup j := by
    simp [sourceRows,Arena.clearedRows_lookup,na,no]
  have resident : (sourceRows h a old).lookup r=some (Arena.dataFields published) := by
    rw [exposed _ base.distinct private_.1,Arena.project_lookup,outPage];rfl
  have header : (sourceRows h a old).lookup d=some (descRow lo hi i) := by
    rw [exposed _ tip.external.1 tip.external.2.1,Arena.project_lookup,outDesc]
    apply congrArg some;funext f;fin_cases f <;> first | rfl | exact branch | exact empty
  have idx : Indexed parent (sourceRows h a old) (.tip (PageResidentMachine.item node store.dir)) := by
    intro e mem
    obtain rfl : e=PageResidentMachine.item node store.dir := by simpa [items] using mem
    exact ⟨_,d,resident,link,lo,hi,i,header,keep _ _ low,keep _ _ high,.tip (keep _ _ entry)⟩
  obtain ⟨baseRow,br,attrs⟩ := base.header
  have foreignImage (j) (mem : j∈image.rows) := other j (fun eq => base.resident_external (show r∈image.rows from eq ▸ mem)) (fun eq => tip.external.2.2 (eq ▸ mem))
  have base' : Parametric.SecondaryHeader.At t.heap r a image history :=
    ⟨⟨_,outPage,vert,ct⟩,⟨_,(other _ base.distinct.symm tip.external.1.symm).trans br,attrs⟩,base.state.mono foreignImage,
     base.distinct,base.resident_external,base.header_external,base.count⟩
  have managed := owned.move (other _ base.distinct.symm tip.external.1.symm) (fun j mem =>
    other j (fun eq => private_.1 (show r∈old from eq ▸ mem)) (fun eq => tip.external.2.1 (eq ▸ mem)))
  have tip' : ParentTip h r d a old image := ⟨⟨_,outPage,link⟩,⟨_,i,outDesc,branch,empty,sameCore ▸ entry⟩,tip.distinct,tip.external⟩
  refine ⟨t,root,run,sz,keys,rfl,rfl,⟨⟨_,keepFull _ _ resident,rfl⟩,numeric.mono keep,canonical,fun e he => (children e he).mono keep,idx⟩,
    base',managed,tip',other,sameCore,?_,?_⟩
  · change (h.lookup r).map _=(s.heap.lookup (parent node)).map _
    simp only [outPage,pR,Option.map_some,Option.some.injEq];funext j;fin_cases j <;> rfl
  · simp only [tail,show t.heap=h from rfl,outDesc,td,Option.map_some,Option.some.injEq];funext j;fin_cases j <;> rfl

def program := Routine.seq 0 (repoint.code 0) NavigationRenewal.program

/-- Install an edited numeric page and its new historical sidecar. The
next parent sees a coherently updated durable tip at the same address.
The only live-size change is the exact replacement of the routing arena. -/
theorem commit_runs {α β : Type} (child childSlot : α→ℕ) (parent parentSlot : β→ℕ)
    (s : Mem) (node : β) (store : RecordKeys.Store α) (old : List ℕ) {fb tag a image history d new}
    (base : Parametric.SecondaryHeader.At s.heap (parent node) a image history) (owned : Owned s.heap a old)
    (private_ : Foreign old (parent node) a image) (dest : s.reg 45=.ptr (parent node)) (ptr : s.reg 0=.ptr new)
    (arity : s.reg 40=.scalar (store.arity:ℝ)) (tip : ParentTip s.heap (parent node) d a old image)
    (page : Ref child (core s.heap (parent node) d a old) store.dir new)
    (canonical : NavigationTraversal.Canonical store.dir)
    (children : ∀e∈items store.dir,NavigationBuildMachine.Bounds child childSlot fb tag (core s.heap (parent node) d a old) e) :
    let n := NavigationTraversal.count store.dir
    ∃ u ns side lo hi root,program.Runs s u (18*(236*n+117)+4*old.length+44) (s.size+5+6*n) ∧
      u.reg 0=.ptr lo ∧ u.reg 21=.ptr hi ∧ u.reg 22=.ptr side ∧ u.reg 45=.ptr (parent node) ∧
      NavigationSidecar.At child childSlot fb tag (Arena.project u.heap) store side lo hi ∧
      NavigationBuildMachine.Bounds parent (Function.update parentSlot node lo) fb tag (Arena.project u.heap) (PageResidentMachine.item node store.dir) ∧
      HierarchySeekMachine.Held (Arena.project u.heap) a 3 (.ptr side) ∧
      Owned u.heap a ns ∧ Parametric.SecondaryHeader.At u.heap (parent node) a image history ∧ Foreign ns (parent node) a image ∧
      Source child childSlot parent fb tag u.heap node store a root ns ∧ ParentTip u.heap (parent node) d a ns image ∧
      ns.toFinset=u.heap.keys\s.heap.keys ∧ ns.length≤4+6*n ∧ u.size+old.length=s.size+ns.length ∧
      (∀j∈old,u.heap.lookup j=none) ∧ (∀j,j≠a → j≠parent node → j≠d → j∉old → j∈s.heap.keys → u.heap.lookup j=s.heap.lookup j) ∧
      core u.heap (parent node) d a ns=core s.heap (parent node) d a old ∧
      higher u.heap (parent node)=higher s.heap (parent node) ∧ tail u.heap d=tail s.heap d := by
  let n := NavigationTraversal.count store.dir
  obtain ⟨t,root,edit,sz,keys,at_,count,source,sec,before,tip',frame,fixed,highPage,highDesc⟩ :=
    repoint_runs child childSlot parent s node store old base owned private_ dest ptr tip page canonical children
  obtain ⟨u,ns,side,lo,hi,finish,left,right,sidePtr,res,nav,bounds,publishedNav,owner,base',external,source',fresh,len,size,gone,other,same⟩ :=
    NavigationRenewal.renew_runs child childSlot parent parentSlot t node store old sec before private_ (at_.trans dest) (count.trans arity) source
  have extent := NavigationRenewal.sourceRows_eq same
  have core_ : core u.heap (parent node) d a ns=core t.heap (parent node) d a old := congrArg (fun h => Arena.clearedRows h [parent node,d]) extent
  obtain ⟨r,rr,link⟩ := tip'.field
  obtain ⟨row,i,desc,branch,nil_,entry⟩ := tip'.descriptor
  have unowned : d∉ns := by
    intro hit
    have outside_ := List.mem_toFinset.mpr hit
    rw [fresh,Finset.mem_sdiff] at outside_
    exact outside_.2 (Finmap.mem_of_lookup_eq_some desc)
  have tip_ : ParentTip u.heap (parent node) d a ns image :=
    ⟨⟨_,(other _ base.distinct private_.1 (Finmap.mem_of_lookup_eq_some rr)).trans rr,link⟩,
     ⟨_,i,(other _ tip.external.1 tip.external.2.1 (Finmap.mem_of_lookup_eq_some desc)).trans desc,branch,nil_,core_ ▸ entry⟩,
     tip.distinct,tip.external.1,unowned,tip.external.2.2⟩
  have run := Routine.seq_runs 0 edit finish
  refine ⟨u,ns,side,lo,hi,root,run.mono ?_ ?_,left,right,sidePtr,res,nav,bounds,publishedNav,owner,base',external,source',tip_,?_,len,?_,gone,?_,core_.trans fixed,?_,?_⟩
  · change 14+1+(18*(236*n+117)+4*old.length+29)≤18*(236*n+117)+4*old.length+44;omega
  · change max s.size (t.size+5+6*n)≤s.size+5+6*n;omega
  · rwa [keys] at fresh
  · omega
  · intro j na nr nd no live
    exact (other j na no (keys ▸ live)).trans (frame j nr nd)
  · exact (congrArg (Option.map _) (other _ base.distinct private_.1 (Finmap.mem_of_lookup_eq_some rr))).trans highPage
  · exact (congrArg (Option.map _) (other _ tip.external.1 tip.external.2.1 (Finmap.mem_of_lookup_eq_some desc))).trans highDesc

end DCH.IntervalTree.Sentinels.Symbolic.RecordKeys.NavigationCommit
