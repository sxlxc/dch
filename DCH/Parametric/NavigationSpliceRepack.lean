module

public import DCH.Parametric.NavigationChildren
public import DCH.Parametric.NavigationRepack
import Mathlib.Tactic

/-! Replace a single child by two at its actual position in a resident
directory. The search, list insertion, balanced directory packing and
both arena replacements execute on the same heap. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree.Sentinels.Symbolic.RecordKeys.NavigationSpliceRepack
open PointerMachine Arena HeapFrame BTree BTree.Addressed.DirectoryMachine Merger.Physical.BridgeCode
open PageEditMachine (Ref Kept)
open PagePackMachine (Forest)
open NavigationCommit (core ParentTip)
open NavigationChildren (Cell Spine RowsAt cells start)
open scoped Classical

abbrev Mem := NavigationRepack.Mem
def program := Routine.seq 0 NavigationChildren.program NavigationRepack.program

def Preserves {F} (h k : Rows F) := ∀j row,h.lookup j=some row → k.lookup j=some row

theorem localKept (h : Rows F) (xs : List ℕ) : Preserves (Arena.clearedRows h xs) h := by
  intro j row rd;rw [Arena.clearedRows_lookup] at rd;split at rd <;> simp_all

theorem hide {h k : Rows F} (keep : Preserves h k) (xs : List ℕ) : Preserves (Arena.clearedRows h xs) (Arena.clearedRows k xs) := by
  intro j row rd;rw [Arena.clearedRows_lookup] at rd ⊢;split at rd <;> rename_i mem
  · contradiction
  · rw [ite_eq_right mem];exact keep _ _ rd

theorem projected {h k : Rows 6} (keep : Preserves h k) : Preserves (Arena.project (F:=4) h) (Arena.project k) := by
  intro j row rd;rw [Arena.project_lookup] at rd ⊢
  cases hit : h.lookup j with
  | none => simp [hit] at rd
  | some v => rw [keep _ _ hit];rwa [hit] at rd

private theorem away {h k : Rows 6} (keep : Preserves h k) {j} (mem : j∈h.keys) : k.lookup j=h.lookup j := by
  obtain ⟨row,rd⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp mem);exact (keep _ _ rd).trans rd.symm

theorem core_kept {h k : Rows 6} (keep : Preserves h k) (r d a : ℕ) (ns : List ℕ) :
    Kept (core h r d a ns) (core k r d a ns) := by
  rw [NavigationPageArena.flat,NavigationPageArena.flat];exact hide (projected keep) _

theorem lift {h k r d a v n ord nav} (rep : NavigationRepack.Resident h r d a v n ord nav) (keep : Preserves h k) :
    NavigationRepack.Resident k r d a v n ord nav := by
  obtain ⟨hdr,desc,_⟩ := rep.receipt.head
  have rec_ := rep.receipt.move (away keep (Finmap.mem_of_lookup_eq_some desc)) (fun j mem => away keep (rep.receipt.managed.live (List.mem_toFinset.mpr mem)))
  have later := hide keep ord
  obtain ⟨row,rd,_⟩ := rep.base.ports
  obtain ⟨hd,hr,_⟩ := rep.base.header
  have base := NavigationRetirement.base_move rep.base (away later (Finmap.mem_of_lookup_eq_some rd)) (away later (Finmap.mem_of_lookup_eq_some hr))
    (fun j mem => away later (rep.base.state.live mem))
  have owner := rep.nav.move (away later (Finmap.mem_of_lookup_eq_some hr)) (fun j mem => away later (rep.nav.managed.live (List.mem_toFinset.mpr mem)))
  obtain ⟨p,pr,l⟩ := rep.tip.field
  obtain ⟨d_,i,dd,e,b,t⟩ := rep.tip.descriptor
  exact ⟨rec_,base,owner,rep.external,⟨⟨p,later _ _ pr,l⟩,⟨d_,i,later _ _ dd,e,b,core_kept later _ _ _ _ _ _ t⟩,rep.tip.distinct,rep.tip.external⟩⟩

/-- The external spine occupies one persistent cell per child.
All references and resident-owned arenas live outside those cells. -/
def externalHeap (h : Rows 6) (xs : List Cell) := Arena.clearedRows h (cells xs)

theorem no_alias {h : Rows 6} {cs : List Cell} {j} (live : j∈(externalHeap h cs).keys) : j∉cells cs := by
  obtain ⟨row,rd⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp live)
  change (Arena.clearedRows h (cells cs)).lookup j=some row at rd
  rw [Arena.clearedRows_lookup] at rd;split at rd <;> simp_all

theorem localized {h : Rows 6} (cs : List Cell) (r d a : ℕ) (ord nav : List ℕ) (s : RowsAt h cs)
    (free : ∀j∈cells cs,j∉r::d::a::nav ∧ j∉ord) :
    RowsAt (Arena.clearedRows (Arena.clearedRows h ord) (r::d::a::nav)) cs := by
  apply s.move;intro c mem
  obtain ⟨other,prior⟩ := free _ (List.mem_map_of_mem mem)
  simp [Arena.clearedRows_lookup,other,prior]

theorem projectedCore (h : Rows 6) (r d a : ℕ) (nav : List ℕ) :
    Arena.project (F:=4) (Arena.clearedRows h (r::d::a::nav))=core h r d a nav := by
  rw [NavigationPageArena.flat];apply Finmap.ext_lookup;intro i
  simp only [Arena.project_lookup,Arena.clearedRows_lookup]
  by_cases hi : i∈r::d::a::nav <;> simp [hi]

private theorem commute (h : Rows F) (xs ys : List ℕ) :
    Arena.clearedRows (Arena.clearedRows h xs) ys=Arena.clearedRows (Arena.clearedRows h ys) xs := by
  apply Finmap.ext_lookup;intro i;simp only [Arena.clearedRows_lookup];split <;> split <;> simp_all

theorem trimCore (h : Rows 6) (cs : List Cell) (ord nav : List ℕ) (r d a : ℕ) :
    core (Arena.clearedRows (externalHeap h cs) ord) r d a nav=Arena.clearedRows (core (Arena.clearedRows h ord) r d a nav) (cells cs) := by
  unfold externalHeap;rw [commute h _ ord,NavigationRepack.core_clear]

theorem restrict {h r d a v n ord nav} (rep : NavigationRepack.Resident h r d a v n ord nav) (cs : List Cell) (spine : RowsAt h cs)
    (free : ∀j∈cells cs,j≠r ∧ j≠d ∧ j≠a ∧ j∉ord ∧ j∉nav ∧ j∉v.rows) :
    NavigationRepack.Resident (externalHeap h cs) r d a v n ord nav := by
  have neither (j) (ne : j∉cells cs) : (externalHeap h cs).lookup j=h.lookup j := by simp [externalHeap,Arena.clearedRows_lookup,ne]
  have exposed (j) (ne : j∉cells cs) : (Arena.clearedRows (externalHeap h cs) ord).lookup j=(Arena.clearedRows h ord).lookup j := by
    simp [Arena.clearedRows_lookup,neither _ ne]
  have rd : r∉cells cs := fun m => (free r m).1 rfl
  have dd : d∉cells cs := fun m => (free d m).2.1 rfl
  have ad : a∉cells cs := fun m => (free a m).2.2.1 rfl
  have receipts := rep.receipt.move (neither _ dd) (fun j mem => neither _ (fun m => (free j m).2.2.2.1 mem))
  have base := NavigationRetirement.base_move rep.base (exposed _ rd) (exposed _ ad) (fun j mem => exposed _ (fun m => (free j m).2.2.2.2.2 mem))
  have nav_ := rep.nav.move (exposed _ ad) (fun j mem => exposed _ (fun m => (free j m).2.2.2.2.1 mem))
  obtain ⟨p,pr,port⟩ := rep.tip.field
  obtain ⟨data,term,hit,e,empty,record⟩ := rep.tip.descriptor
  have numeric : (Arena.project (F:=4) h).lookup term=some (row .nil .nil (.ptr r) .nil) := by
    rw [NavigationPageArena.flat] at record
    exact projected (localKept h ord) _ _ (localKept _ _ _ _ record)
  have absent : term∉cells cs := by
    intro mem
    obtain ⟨b,in_,eq⟩ := List.mem_map.mp mem
    have field {xs} (chain : RowsAt h xs) (mem : b∈xs) : ∃row,h.lookup b.address=some row ∧ row 0=.ptr b.descriptor := by
      induction xs with
      | nil => simp at mem
      | cons q qs ih =>
        rcases List.mem_cons.mp mem with rfl|tail
        · exact ⟨_,chain.1,rfl⟩
        · exact ih chain.2 tail
    obtain ⟨data,rd,tag⟩ := field spine in_
    have conflict := ((congrFun (Option.some.inj ((show (Arena.project h).lookup b.address=some (Arena.dataFields data) by simp [Arena.project_lookup,rd]).symm.trans (eq ▸ numeric))) 0))
    exact Word.noConfusion (tag.symm.trans conflict)
  refine ⟨receipts,base,nav_,rep.external,⟨⟨_,(exposed _ rd).trans pr,port⟩,
    ⟨_,term,(exposed _ dd).trans hit,e,empty,?_⟩,rep.tip.distinct,rep.tip.external⟩⟩
  rw [trimCore,Arena.clearedRows_lookup,ite_eq_right absent];exact record

theorem splice_preserving_runs {α β : Type} (child childSlot : α→ℕ) (parent parentSlot : β→ℕ)
    (s : Mem) (node : β) (fallback : RecordKeys.Item α) (entries : List (RecordKeys.Item α)) (arity : ℕ)
    (pre : List Cell) (c : Cell) (post : List Cell) (left right : ℕ) (ordinary history : List ℕ)
    {fb tag a d v n i}
    (resident : NavigationRepack.Resident (externalHeap s.heap (pre++c::post)) (parent node) d a v n ordinary history)
    (spine : Spine s.heap (pre++c::post)) (before : ∀q∈pre,q.descriptor≠c.descriptor)
    (held : ∃ row,s.heap.lookup d=some row ∧ row 4=start (pre++c::post))
    (dest : s.reg 45=.ptr (parent node)) (target : s.reg 0=.ptr c.descriptor) (first : s.reg 1=.ptr left) (second : s.reg 2=.ptr right)
    (count : s.reg 40=.scalar (arity:ℝ)) (nonempty : entries≠[])
    (saved : Ref child (core (Arena.clearedRows (externalHeap s.heap (pre++c::post)) ordinary) (parent node) d a history) (.tip fallback) i)
    (refs : List.Forall₂ (fun j e => Ref child (core (Arena.clearedRows (externalHeap s.heap (pre++c::post)) ordinary) (parent node) d a history)
      (.tip e) j) (pre.map Cell.descriptor++left::right::post.map Cell.descriptor) entries)
    (children : ∀e∈entries,NavigationBuildMachine.Bounds child childSlot fb tag
      (core (Arena.clearedRows (externalHeap s.heap (pre++c::post)) ordinary) (parent node) d a history) e) :
    let store := (RecordKeys.Store.pack fallback entries arity).ret
    let N := NavigationTraversal.count store.dir
    ∃ u g ord nav side lo hi root,program.Runs s u
      (9*pre.length+4*ordinary.length+18*(600*entries.length+14)+4*history.length+18*(236*N+117)+90)
      (max (s.size+1) (s.size+1-ordinary.length+1+12*entries.length+5+6*N)) ∧
      u.reg 45=.ptr (parent node) ∧ g∉s.heap.keys ∧ Spine u.heap (pre++⟨c.address,left⟩::⟨g,right⟩::post) ∧
      (∃ row,u.heap.lookup d=some row ∧ row 4=start (pre++⟨c.address,left⟩::⟨g,right⟩::post)) ∧
      NavigationRepack.Resident (externalHeap u.heap (pre++⟨c.address,left⟩::⟨g,right⟩::post)) (parent node) d a v n ord nav ∧
      NavigationRenewal.Source child childSlot parent fb tag u.heap node store a root nav ∧
      NavigationSidecar.At child childSlot fb tag (Arena.project u.heap) store side lo hi ∧
      NavigationBuildMachine.Bounds parent (Function.update parentSlot node lo) fb tag (Arena.project u.heap) (PageResidentMachine.item node store.dir) ∧
      HierarchySeekMachine.Held (Arena.project u.heap) a 3 (.ptr side) ∧
      ord.length≤1+12*entries.length ∧ nav.length≤4+6*N ∧
      u.size+ordinary.length+history.length=s.size+1+ord.length+nav.length ∧
      core (Arena.clearedRows (externalHeap u.heap (pre++⟨c.address,left⟩::⟨g,right⟩::post)) ord) (parent node) d a nav=
        core (Arena.clearedRows (externalHeap s.heap (pre++c::post)) ordinary) (parent node) d a history ∧
      NavigationCommit.higher u.heap (parent node)=NavigationCommit.higher s.heap (parent node) ∧
      Preserves (Arena.clearedRows (Arena.clearedRows (externalHeap s.heap (pre++c::post)) ordinary)
        (parent node::d::a::history)) (Arena.clearedRows (Arena.clearedRows
          (externalHeap u.heap (pre++⟨c.address,left⟩::⟨g,right⟩::post)) ord) (parent node::d::a::nav)) := by
  let r := parent node
  let prev := pre++c::post
  obtain ⟨p,pr,edge⟩ := resident.tip.field
  have source := localKept s.heap (cells prev)
  have live := localKept (externalHeap s.heap prev) ordinary
  have exposed : s.heap.lookup r=some p := source _ _ (live _ _ pr)
  obtain ⟨m,g,edit,ms,fresh,chain,streamHead,extra,_,resPtr,_,frame,coreEq⟩ :=
    NavigationChildren.splice_runs s pre c post left right r d spine before ⟨p,exposed,edge⟩ held dest target first second
  let now := pre++⟨c.address,left⟩::⟨g,right⟩::post
  change externalHeap m.heap now=externalHeap s.heap prev at coreEq
  have state : NavigationRepack.Resident (externalHeap m.heap now) r d a v n ordinary history := coreEq ▸ resident
  have keep : Preserves (externalHeap s.heap prev) m.heap := coreEq ▸ localKept m.heap (cells now)
  have saved_ := core_kept (hide keep ordinary) r d a history
  have clean := localKept (externalHeap m.heap now) ordinary
  obtain ⟨desc,di,dp,_,_,_⟩ := state.tip.descriptor
  obtain ⟨_,pR,_⟩ := state.tip.field
  obtain ⟨_,hR,_⟩ := state.base.header
  have free (j) (mem : j∈cells now) : j∉r::d::a::history ∧ j∉ordinary := by
    have outside (q) (alive : q∈(externalHeap m.heap now).keys) : j≠q := fun eq => no_alias alive (eq ▸ mem)
    have kept {q} (alive : q∈(Arena.clearedRows (externalHeap m.heap now) ordinary).keys) : q∈(externalHeap m.heap now).keys := by
      obtain ⟨row,rd⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp alive);exact Finmap.mem_of_lookup_eq_some (clean _ _ rd)
    exact ⟨by simpa only [List.mem_cons,not_or] using
      And.intro (outside _ (kept (Finmap.mem_of_lookup_eq_some pR))) (And.intro (outside _ (kept (Finmap.mem_of_lookup_eq_some dp)))
      (And.intro (outside _ (kept (Finmap.mem_of_lookup_eq_some hR))) (fun (has : j∈history) => no_alias (kept (state.nav.managed.live (List.mem_toFinset.mpr has))) mem))),
      fun has => no_alias (state.receipt.managed.live (List.mem_toFinset.mpr has)) mem⟩
  let q := Arena.clearedRows m.heap ordinary
  have ee := projectedCore q r d a history
  have typed : List.Forall₂ (fun z e => Ref child (Arena.project (Arena.clearedRows q (r::d::a::history))) (.tip e) z.descriptor) now entries := by
    rw [ee]
    apply (List.forall₂_map_left_iff (R:=fun j e => Ref child (core q r d a history) (.tip e) j) (f:=Cell.descriptor)).mp
    simpa [now] using refs.imp (fun _ _ ref => ref.mono saved_)
  have stream := NavigationChildren.forest child now entries (localized now r d a ordinary history chain.chain free) typed
  rw [ee] at stream
  obtain ⟨u,ord,nav,side,lo,hi,root,packed,_,_,_,res,rep,lookup,indexed,cached,atSide,ordCap,navCap,size,kernel,foreign_,separate,f4,higher⟩ :=
    NavigationRepack.repack_preserving_runs child childSlot parent parentSlot m node fallback entries arity ordinary history
      (lift resident keep) streamHead (fun bad => (nonempty bad).elim) resPtr (extra.trans count) (saved.mono saved_) stream
      (fun e he => (children e (by simpa [nonempty] using he)).mono saved_)
  have sameCell (b) (mem : b∈now) : u.heap.lookup b.address=m.heap.lookup b.address := by
    have fm := free _ (List.mem_map_of_mem mem)
    obtain ⟨nr,nd,na,no⟩ := (show b.address≠r ∧ b.address≠d ∧ b.address≠a ∧ b.address∉history by simpa using fm.1)
    obtain ⟨row,hit⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp (chain.chain.live mem))
    exact (foreign_ _ _ nr nd na no (by simp [Arena.clearedRows_lookup,fm.2,hit])).trans hit.symm
  have ends : Spine u.heap now := ⟨chain.unique,chain.chain.move sameCell⟩
  obtain ⟨h,hd,link⟩ := held
  have dc : d≠c.address := fun eq => no_alias (Finmap.mem_of_lookup_eq_some (live _ _ resident.tip.descriptor.choose_spec.choose_spec.1))
    (eq ▸ List.mem_map_of_mem (List.mem_append_right _ List.mem_cons_self))
  have mg : m.heap.lookup d=some h := (frame d dc (fun eq => fresh (eq ▸ Finmap.mem_of_lookup_eq_some hd))).trans hd
  obtain ⟨hdr,ur,_⟩ := rep.receipt.head
  have bind : hdr 4=h 4 := by simpa [mg,ur] using f4
  have startEq : start prev=start now := by cases pre <;> rfl
  let N := NavigationTraversal.count (RecordKeys.Store.pack fallback entries arity).ret.dir
  have protected_ (j) (mem : j∈cells now) : j≠r ∧ j≠d ∧ j≠a ∧ j∉ord ∧ j∉nav ∧ j∉v.rows := by
    have f := free _ mem
    obtain ⟨nr,nd,na,_⟩ := (show j≠r ∧ j≠d ∧ j≠a ∧ j∉history by simpa using f.1)
    have alive := chain.chain.live (List.mem_map.mp mem).choose_spec.1
    have current : j∈(Arena.clearedRows m.heap ordinary).keys := by
      rw [NavigationProtectedRefresh.cleared_keys,Finset.mem_sdiff]
      exact ⟨(List.mem_map.mp mem).choose_spec.2 ▸ alive,fun x => f.2 (List.mem_toFinset.mp x)⟩
    exact ⟨nr,nd,na,(separate _ current).1,(separate _ current).2,fun image => no_alias
      (Finmap.mem_of_lookup_eq_some (clean _ _ (Finmap.mem_iff.mp (Finmap.mem_keys.mp (state.base.state.live image))).choose_spec)) mem⟩
  have final_ := restrict rep now ends.chain protected_
  have fixed : core (Arena.clearedRows (externalHeap u.heap now) ord) r d a nav=
      core (Arena.clearedRows (externalHeap s.heap prev) ordinary) r d a history := by
    rw [trimCore,kernel,←trimCore,coreEq]
  have walk := Routine.seq_runs 0 edit packed
  refine ⟨u,g,ord,nav,side,lo,hi,root,walk.mono ?_ ?_,res,fresh,ends,⟨hdr,ur,bind.trans (link.trans startEq)⟩,
    final_,lookup,indexed,cached,atSide,ordCap,navCap,?_,fixed,?_,?_⟩
  · change 9*pre.length+32+1+(4*ordinary.length+18*(600*entries.length+14)+4*history.length+18*(236*N+117)+57)≤
      9*pre.length+4*ordinary.length+18*(600*entries.length+14)+4*history.length+18*(236*N+117)+90;omega
  · change max (s.size+1) (max m.size (m.size-ordinary.length+1+12*entries.length+5+6*N))≤
      max (s.size+1) (s.size+1-ordinary.length+1+12*entries.length+5+6*N);omega
  · omega
  · exact higher.trans (congrArg (Option.map (Arena.linkFields (F:=4)))
      ((keep _ _ (live _ _ pr)).trans exposed.symm))
  · intro j v rd
    have lookup : (Arena.project (Arena.clearedRows (Arena.clearedRows (externalHeap s.heap prev) ordinary)
        (r::d::a::history))).lookup j=some (Arena.dataFields (F:=4) v) := by
      rw [Arena.project_lookup,rd];rfl
    rw [projectedCore,←fixed,←projectedCore,Arena.project_lookup] at lookup
    obtain ⟨val,eq,_⟩ := Option.map_eq_some_iff.mp lookup
    rw [eq]
    have previous := hide keep ordinary
    rw [Arena.clearedRows_lookup] at rd
    split at rd
    · contradiction
    · rename_i miss
      simp only [List.mem_cons,not_or] at miss
      have current := foreign_ j v miss.1 miss.2.1 miss.2.2.1 miss.2.2.2 (previous _ _ rd)
      have same := localKept u.heap (cells now) j val (localKept _ ord _ _ (localKept _ _ _ _ eq))
      exact same.symm.trans current

theorem splice_repack_runs {α β : Type} (child childSlot : α→ℕ) (parent parentSlot : β→ℕ)
    (s : Mem) (node : β) (fallback : RecordKeys.Item α) (entries : List (RecordKeys.Item α)) (arity : ℕ)
    (pre : List Cell) (c : Cell) (post : List Cell) (left right : ℕ) (ordinary history : List ℕ)
    {fb tag a d v n i}
    (resident : NavigationRepack.Resident (externalHeap s.heap (pre++c::post)) (parent node) d a v n ordinary history)
    (spine : Spine s.heap (pre++c::post)) (before : ∀q∈pre,q.descriptor≠c.descriptor)
    (held : ∃ row,s.heap.lookup d=some row ∧ row 4=start (pre++c::post))
    (dest : s.reg 45=.ptr (parent node)) (target : s.reg 0=.ptr c.descriptor) (first : s.reg 1=.ptr left) (second : s.reg 2=.ptr right)
    (count : s.reg 40=.scalar (arity:ℝ)) (nonempty : entries≠[])
    (saved : Ref child (core (Arena.clearedRows (externalHeap s.heap (pre++c::post)) ordinary) (parent node) d a history) (.tip fallback) i)
    (refs : List.Forall₂ (fun j e => Ref child (core (Arena.clearedRows (externalHeap s.heap (pre++c::post)) ordinary) (parent node) d a history)
      (.tip e) j) (pre.map Cell.descriptor++left::right::post.map Cell.descriptor) entries)
    (children : ∀e∈entries,NavigationBuildMachine.Bounds child childSlot fb tag
      (core (Arena.clearedRows (externalHeap s.heap (pre++c::post)) ordinary) (parent node) d a history) e) :
    let store := (RecordKeys.Store.pack fallback entries arity).ret
    let N := NavigationTraversal.count store.dir
    ∃ u g ord nav side lo hi root,program.Runs s u
      (9*pre.length+4*ordinary.length+18*(600*entries.length+14)+4*history.length+18*(236*N+117)+90)
      (max (s.size+1) (s.size+1-ordinary.length+1+12*entries.length+5+6*N)) ∧
      u.reg 45=.ptr (parent node) ∧ g∉s.heap.keys ∧ Spine u.heap (pre++⟨c.address,left⟩::⟨g,right⟩::post) ∧
      (∃ row,u.heap.lookup d=some row ∧ row 4=start (pre++⟨c.address,left⟩::⟨g,right⟩::post)) ∧
      NavigationRepack.Resident (externalHeap u.heap (pre++⟨c.address,left⟩::⟨g,right⟩::post)) (parent node) d a v n ord nav ∧
      NavigationRenewal.Source child childSlot parent fb tag u.heap node store a root nav ∧
      NavigationSidecar.At child childSlot fb tag (Arena.project u.heap) store side lo hi ∧
      NavigationBuildMachine.Bounds parent (Function.update parentSlot node lo) fb tag (Arena.project u.heap) (PageResidentMachine.item node store.dir) ∧
      HierarchySeekMachine.Held (Arena.project u.heap) a 3 (.ptr side) ∧
      ord.length≤1+12*entries.length ∧ nav.length≤4+6*N ∧
      u.size+ordinary.length+history.length=s.size+1+ord.length+nav.length ∧
      core (Arena.clearedRows (externalHeap u.heap (pre++⟨c.address,left⟩::⟨g,right⟩::post)) ord) (parent node) d a nav=
        core (Arena.clearedRows (externalHeap s.heap (pre++c::post)) ordinary) (parent node) d a history := by
  obtain ⟨u,g,ord,nav,side,lo,hi,root,run,arg,fresh,chain,hd,res,src,at_,bound,ptr,cap,lim,size,same,_,_⟩ :=
    splice_preserving_runs child childSlot parent parentSlot s node fallback entries arity pre c post left right
      ordinary history resident spine before held dest target first second count nonempty saved refs children
  exact ⟨u,g,ord,nav,side,lo,hi,root,run,arg,fresh,chain,hd,res,src,at_,bound,ptr,cap,lim,size,same⟩

end DCH.IntervalTree.Sentinels.Symbolic.RecordKeys.NavigationSpliceRepack
