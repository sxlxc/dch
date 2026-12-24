module

public import DCH.Merger.Machine.LostEqualityDirectoryEdit

/-! Allocate a physical historical site cell when a forward cell or
reversed band is emitted. Its successor can be an existing suffix. Its
right endpoint is recorded for the subsequent incoming-cell publication. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.EqualityIndex
open PointerMachine FingerTree.Code SourceSplice SharedHandle BridgeCode Publish Historical
open scoped Classical

def siteData (l r owner publicId tail : Word) : Fin 9→Word :=
  Function.update (Function.update (Function.update (Function.update (Function.update (fun _ => .nil) 0 l) 1 tail) 2 r) 3 owner) 4 publicId

def fillSite : Code := ops [.write 64 0 70,.write 64 1 52,.write 64 2 71,.write 64 3 72,.write 64 4 73,.assignment (.copy 64 52)]
def emitSite : Routine R F := .seq 5 (allocate 64) (fillSite.code 5)
def emission (s : Mem) : Mem := ⟨Function.update (Function.update s.reg 64 (.ptr (fresh s))) 52 (.ptr (fresh s)),
  s.heap.insert (fresh s) (siteData (s.reg 70) (s.reg 71) (s.reg 72) (s.reg 73) (s.reg 52))⟩

theorem emit_exec (s : Mem) : emitSite.Runs s (emission s) (1+1+fillSite.cost) (s.size+1) := by
  have fill : fillSite.exec (allocation s 64)=some (emission s) := by
    simp [fillSite,emission,siteData,allocation,ops,Script.exec,Atom.exec,Assignment.eval,Store.put]
  have sz : (allocation s 64).size=s.size+1 := by simp [allocation,Store.size,insertKeys,Finset.card_insert_of_notMem (fresh_unused s)]
  simpa [emitSite,sz] using Routine.seq_runs 5 (allocate_runs s 64) (fillSite.sound 5 fill).1

theorem EndRow.allocated {h k : Storage} {ids} (al : Allocated h k ids) {e : EndRow} (old : e.Stored h) : e.Stored k := by
  obtain ⟨d,pos,num,den⟩ := old.column
  exact ⟨⟨d,pos,allocated_read al num,allocated_read al den⟩,fun g => allocated_read al (old.shells g)⟩

theorem SiteRow.allocated {h k : Storage} {ids} (al : Allocated h k ids) {v : SiteRow} {n} (st : v.Stored h n) : v.Stored k n := by
  refine ⟨allocated_read al st.1,allocated_read al st.2.1,?_⟩
  intro e f eq
  obtain ⟨r,one,two⟩ := st.2.2 e f eq
  exact ⟨allocated_read al r,EndRow.allocated al one,EndRow.allocated al two⟩

theorem Segment.allocated {h k : Storage} {ids} (al : Allocated h k ids) {stop xs} (st : Segment h stop xs) : Segment k stop xs := by
  induction xs with
  | nil => trivial
  | cons z zs ih => exact ⟨SiteRow.allocated al st.1,st.2.1,ih st.2.2⟩

theorem StampRows.allocated {h k : Storage} {ids} (al : Allocated h k ids) {stop rs} (old : StampRows h stop rs) : StampRows k stop rs := by
  induction rs with
  | nil => trivial
  | cons r rs ih => exact ⟨allocated_read al old.1,allocated_read al old.2.1,base_live al old.2.2.1,old.2.2.2.1,ih old.2.2.2.2⟩

/-- The same allocation constructs the sentinel when the optional pair
is null and the owner is the archive's first endpoint. -/
theorem emit_site (s : Mem) (ends : Option (EndRow×EndRow)) (owner : ℕ) (visible : Word) (stop : Word) (xs : List SiteRow) (rs : Stamps)
    (site : Segment s.heap stop xs) (names : StampRows s.heap stop rs) (coords : rs.map Prod.fst=xs.map SiteRow.addr)
    (alive : stop=.nil ∨ ∃i,stop=.ptr i ∧ i∈s.heap.keys) (bound : owner∈s.heap.keys)
    (left : s.reg 70=name (ends.map (fun es => es.1.addr))) (right : s.reg 71=visible) (target : s.reg 72=.ptr owner)
    (tag : ∀a b,ends=some (a,b) → visible=.ptr b.addr ∧ a.Stored s.heap ∧ b.Stored s.heap)
    (tail : s.reg 52=headTo stop xs) :
    let t := emission s
    let row : SiteRow := ⟨fresh s,ends⟩
    emitSite.Runs s t (1+1+fillSite.cost) (s.size+1) ∧ Segment t.heap stop (row::xs) ∧
      StampRows t.heap stop ((row.addr,owner)::rs) ∧ Allocated s.heap t.heap [row.addr] ∧
      read t.heap row.addr 4=some (s.reg 73) ∧ t.reg 52=.ptr row.addr ∧ (∀j : Reg,j∉[52,64] → t.reg j=s.reg j) := by
  let i := fresh s
  let v : SiteRow := ⟨i,ends⟩
  let t := emission s
  have al : Allocated s.heap t.heap [i] := .push .nil _ _ (fresh_unused s)
  have off : Word.ptr i≠stop := by
    rcases alive with rfl|⟨j,rfl,m⟩
    · simp
    · exact fun eq => fresh_unused s ((congrArg (fun n => n∈s.heap.keys) (Word.ptr.inj eq)).mpr m)
  have stored : v.Stored t.heap (headTo stop xs) := by
    refine ⟨?_,?_,?_⟩
    · simp [t,v,i,emission,siteData,FingerTree.Code.read,tail]
    · simp [t,v,i,emission,siteData,FingerTree.Code.read,left]
    · intro a b eq
      obtain ⟨same,one,two⟩ := tag a b eq
      exact ⟨by simp [t,v,i,emission,siteData,FingerTree.Code.read,right,same],EndRow.allocated al one,EndRow.allocated al two⟩
  have heads : stampHead stop rs=headTo stop xs := by cases rs <;> cases xs <;> simp_all [stampHead,headTo]
  refine ⟨emit_exec s,⟨stored,off,site.allocated al⟩,⟨?_,heads ▸ stored.1,base_live al bound,off,names.allocated al⟩,al,?_,rfl,?_⟩
  · simp [emission,siteData,FingerTree.Code.read,target]
  · simp [emission,siteData,FingerTree.Code.read]
  · intro j ne
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at ne
    simp [emission,ne]

end DCH.Merger.Physical.PaperReplace.EqualityIndex
