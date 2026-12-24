module

public import DCH.Unified.Merger.CertRefine.Copy
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.CertRefine
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical PerturbCmp
open DCH.JoinDelete.Physical (Directory)
open DCH.Unified.JoinDelete
open scoped Classical

def Based (d : Directory) (xs : List Cell) : Prop :=
  ∀ c ∈ xs, c.base = d.base c.point

/-- Each locator points to its base, successor and tagged cache. The two
subheaps partition the complete allocation, including hidden occurrences. -/
structure ChainRep (d : Directory) (tag : Tag) (ps : List Point)
    (xs : List Cell) (owned : Rows 10) : Prop where
  points : xs.map Cell.point = ps
  based : Based d xs
  unique : (xs.map Cell.addr).Nodup
  size : owned.keys.card = 2 * ps.length
  links : Copy.Source owned (.report 1) xs
  rows : ∀ c ∈ xs, ∃ a next, owned.lookup c.addr = some (locatorRow c.base a next) ∧
    owned.lookup a = some (pointRow c.point tag)
  cover : ∀ i ∈ owned.keys, ∃ c ∈ xs, i = c.addr ∨
    ∃ next, owned.lookup c.addr = some (locatorRow c.base i next)

theorem head_mem {xs : List Cell} {a : ℕ} (h : head xs = .ptr a) :
    a ∈ xs.map Cell.addr := by
  cases xs <;> simp [head] at *
  exact .inl h.symm

theorem reportSource_mono {h k : Rows 10} {f : Fin 10} {xs : List Cell}
    (src : Copy.Source h (.report f) xs)
    (same : ∀ c ∈ xs, k.lookup c.addr = h.lookup c.addr) : Copy.Source k (.report f) xs := by
  induction xs with
  | nil => trivial
  | cons c cs ih =>
    obtain ⟨⟨r,l,b,n⟩,_,tl⟩ := src
    exact ⟨⟨r,(same c List.mem_cons_self).trans l,b,n⟩,trivial,
      ih tl (fun q hq => same q (.tail _ hq))⟩

private theorem packetSource {d : Directory} {h : Rows 10} {U : Finset Point}
    {ps : List Point} {as_ : List ℕ} {w : Word} (tag : Tag)
    (dir : DirStored10 d h U) (sub : ∀ p ∈ ps, p ∈ U) (pkt : Packet10 d h w ps as_) :
    ∃ xs, Copy.Source h (.vertex tag) xs ∧ w = head xs ∧
      xs.map Cell.point = ps ∧ Based d xs := by
  induction ps generalizing w as_ with
  | nil =>
    cases as_ with
    | nil => exact ⟨[],trivial,pkt,rfl,by simp [Based]⟩
    | cons => exact pkt.elim
  | cons p ps ih =>
    cases as_ with
    | nil => exact pkt.elim
    | cons a as_ =>
      obtain ⟨hw,r,rd,b,tail⟩ := pkt
      obtain ⟨xs,hx,eq,pts,bs⟩ := ih (fun q m => sub q (.tail _ m)) tail
      refine ⟨⟨a,d.base p,p⟩::xs,⟨⟨r,rd,b,eq⟩,dir.1 _ (sub p List.mem_cons_self),hx⟩,
        hw,by simp [pts],?_⟩
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · rfl
      exact bs c hc

private theorem fromSpine {cells : Rows 10} (es : List Copy.Entry) {w : Word}
    (sp : Spine 1 cells w (es.map Copy.Entry.addr))
    (rows : ∀ e ∈ es, ∃ a v, cells.lookup e.addr = some (locatorRow e.src.base a v)) :
    w = head (es.map Copy.Entry.cell) ∧ Copy.Source cells (.report 1) (es.map Copy.Entry.cell) := by
  induction es generalizing w with
  | nil => exact ⟨sp,trivial⟩
  | cons e es ih =>
    obtain ⟨eq,r,rd,tl⟩ := sp
    obtain ⟨a,v,l⟩ := rows e List.mem_cons_self
    obtain rfl := Option.some.inj (rd.symm.trans l)
    obtain ⟨n,h⟩ := ih tl (fun x m => rows x (.tail _ m))
    exact ⟨eq,⟨_,rd,by simp [locatorRow,Copy.Entry.cell],n⟩,trivial,h⟩

def allocChainFromPacketRoutine (tag : Tag) : Program := Copy.routine (.vertex tag)

theorem allocChainFromPacketRoutine_runs (s : Mem) (tag : Tag) {d : Directory}
    {U : Finset Point} {ps : List Point} {as_ : List ℕ}
    (dir : DirStored10 d s.heap U) (sub : ∀ p ∈ ps, p ∈ U)
    (pkt : Packet10 d s.heap (s.reg 0) ps as_) :
    ∃ t owned xs, (allocChainFromPacketRoutine tag).Runs s t
        (38 * ps.length + 12) (s.size + 2 * ps.length) ∧
      t.heap = owned ∪ s.heap ∧ owned.Disjoint s.heap ∧
      t.reg 0 = head xs ∧ ChainRep d tag ps xs owned ∧
      ∀ i : Fin 16, 9 ≤ i.val → t.reg i = s.reg i := by
  obtain ⟨src,h,cur,pts,bs⟩ := packetSource tag dir sub pkt
  obtain ⟨t,es,cs,aux,run,k,order,keep⟩ := Copy.runs s _ src h cur
  have len : src.length = ps.length := by simpa using congrArg List.length pts
  have len' : es.length = ps.length := by simpa [len] using congrArg List.length order
  rw [len] at run
  have dis := rows_disjoint_union_right.mp k.sep
  have row (e) (m : e ∈ es) : (∃ v, cs.lookup e.addr = some (locatorRow e.src.base e.cache v)) ∧
      aux.lookup e.cache = some (pointRow e.src.point tag) := k.rows e m
  obtain ⟨top,links⟩ := fromSpine es k.spine (fun e m => ⟨_,(row e m).1⟩)
  have on (e) (m : e ∈ es) : e.addr ∈ cs :=
    Finmap.mem_keys.mp (k.keys.symm ▸ List.mem_toFinset.mpr (List.mem_map_of_mem m))
  refine ⟨t,cs ∪ aux,es.map Copy.Entry.cell,run,by rw [rows_union_assoc,k.heap],
    rows_disjoint_union_left.mpr ⟨dis.2,k.apart⟩,top,⟨?_,?_,?_,?_,?_,?_,?_⟩,keep⟩
  · rw [List.map_map,← pts,← order,List.map_map]; rfl
  · intro c hc
    obtain ⟨e,m,rfl⟩ := List.mem_map.mp hc
    exact bs e.src (order ▸ List.mem_map_of_mem m)
  · rw [List.map_map]; exact k.unique
  · rw [rows_union_card dis.1,k.keys,List.toFinset_card_of_nodup k.unique,
      List.length_map,k.size,Copy.count,len']; omega
  · apply reportSource_mono links
    intro c hc
    obtain ⟨e,m,rfl⟩ := List.mem_map.mp hc
    exact Finmap.lookup_union_left (on e m)
  · intro c hc
    obtain ⟨e,m,rfl⟩ := List.mem_map.mp hc
    obtain ⟨⟨v,l⟩,r⟩ := row _ m
    have no : e.cache ∉ cs := fun a => dis.1 _ a (Finmap.mem_keys.mp (Finmap.mem_of_lookup_eq_some r))
    exact ⟨e.cache,v,(Finmap.lookup_union_left (on e m)).trans l,
      (Finmap.lookup_union_right no).trans r⟩
  · intro i hi
    rw [Finmap.keys_union,Finset.mem_union] at hi
    rcases hi with hcs | ha
    · rw [k.keys,List.mem_toFinset,List.mem_map] at hcs
      obtain ⟨e,m,rfl⟩ := hcs
      exact ⟨_,List.mem_map_of_mem m,.inl rfl⟩
    rw [k.cacheKeys tag rfl,List.mem_toFinset,List.mem_map] at ha
    obtain ⟨e,m,rfl⟩ := ha
    obtain ⟨v,l⟩ := (row e m).1
    exact ⟨_,List.mem_map_of_mem m,.inr ⟨v,(Finmap.lookup_union_left (on e m)).trans l⟩⟩

def buildReportPacketRoutine (link : Fin 10 := 5) : Program := Copy.routine (.report link)

private theorem packetOfRows {d : Directory} {loc : LocatorTable}
    {f : Fin 10} {h : Rows 10} (es : List Copy.Entry) {w : Word}
    (sp : Spine 1 h w (es.map Copy.Entry.addr))
    (rows : ∀ e ∈ es, ∃ v, h.lookup e.addr = some (Copy.shell (.report f) e v))
    (based : Based d (es.map Copy.Entry.src))
    (named : ∀ c ∈ es.map Copy.Entry.src, c.addr = loc.locate c.point) :
    ReportPacket10 d h loc w ((es.map Copy.Entry.src).map Cell.point) (es.map Copy.Entry.addr) := by
  induction es generalizing w with
  | nil => exact sp
  | cons e es ih =>
    obtain ⟨eq,r,rd,tl⟩ := sp
    obtain ⟨v,l⟩ := rows _ List.mem_cons_self
    obtain rfl := Option.some.inj (rd.symm.trans l)
    refine ⟨eq,_,rd,?_,?_,ih tl (fun x m => rows x (.tail _ m))
      (fun x m => based x (.tail _ m)) (fun x m => named x (.tail _ m))⟩
    · simp [Copy.shell,reportRow,based e.src List.mem_cons_self]
    · simp [Copy.shell,reportRow,named e.src List.mem_cons_self]

theorem buildReportPacketRoutine_runs (s : Mem) (owned frame : Rows 10) (f : Fin 10)
    {d : Directory} {loc : LocatorTable} {xs : List Cell}
    (heap : s.heap = owned ∪ frame) (cur : s.reg 0 = head xs)
    (src : Copy.Source s.heap (.report f) xs) (based : Based d xs)
    (named : ∀ c ∈ xs, c.addr = loc.locate c.point) :
    ∃ t out addrs, (buildReportPacketRoutine f).Runs s t (38 * xs.length + 12)
        (s.size + 2 * xs.length) ∧
      t.heap = owned ∪ out ∪ frame ∧ owned.Disjoint out ∧ out.Disjoint frame ∧
      out.keys = addrs.toFinset ∧ addrs.Nodup ∧ addrs.length = xs.length ∧
      ReportPacket10 d t.heap loc (t.reg 0) (xs.map Cell.point) addrs ∧
      ∀ i : Fin 16, 9 ≤ i.val → t.reg i = s.reg i := by
  obtain ⟨t,es,out,aux,run,k,order,keep⟩ := Copy.runs s _ xs src cur
  have empty : aux = ∅ := by
    have h : aux.keys = ∅ := Finset.card_eq_zero.mp (by simp [k.size,Copy.count])
    apply Finmap.ext_lookup
    intro i
    exact (Finmap.lookup_eq_none.mpr (fun m => by
      have := Finmap.mem_keys.mpr m; rw [h] at this; exact Finset.notMem_empty _ this)).trans
        (by simp)
  have eq : t.heap = out ∪ s.heap := by
    rw [k.heap,empty,show (∅ : Rows 10) ∪ s.heap = s.heap by ext; simp]
  have dis := (rows_disjoint_union_right.mp k.sep).2
  rw [heap] at dis
  obtain ⟨a,b⟩ := rows_disjoint_union_right.mp dis
  have same (e) (m : e ∈ es) : t.heap.lookup e.addr = out.lookup e.addr := by
    rw [eq]
    exact Finmap.lookup_union_left (Finmap.mem_keys.mp (k.keys.symm ▸
      List.mem_toFinset.mpr (List.mem_map_of_mem m)))
  refine ⟨t,out,es.map Copy.Entry.addr,run,by rw [eq,heap,← rows_union_assoc,rows_union_comm a],
    rows_disjoint_comm a,b,k.keys,k.unique,by rw [← order,List.length_map,List.length_map],?_,keep⟩
  rw [← order]
  apply packetOfRows (f:=f) es _ _ (order.symm ▸ based) (order.symm ▸ named)
  · apply k.spine.mono
    intro i hi
    obtain ⟨e,m,rfl⟩ := List.mem_map.mp hi
    exact same e m
  · intro e m
    rw [same e m]
    exact (k.rows e m).1

end DCH.Unified.Merger.CertRefine
