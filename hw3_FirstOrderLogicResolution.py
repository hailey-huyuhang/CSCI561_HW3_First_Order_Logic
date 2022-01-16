import copy
import re
import string
import sys

original_stdout = sys.stdout

DIRECTORY = "input.txt"
num = {}
query = {}
KB_PN = {}
KB_I = {}
alphabet = set(string.ascii_lowercase)
LIMIT = 5000
SENTENCE_TRESHOLD = 400
TOLERATE = 4
record = set()  # TODO: innitialize
# 5000, 30: 3s; 8000:20s not influence input3
# 5000, 30: 5s, not influence input2
# 5000, 30: 3s, not influence input1
# REPEAT_LIMIT = 30  # not good

def print_obj_clause(clause):
    for obj in clause:
        print(obj.literal, end=", ")
def print_kb_i(kb_i):
    for i in range(len(kb_i)):
        with open("KB.txt", "a") as f:
            f.write(f"[{i}]")
            f.write("\n")
            f.write("{")
            for obj in kb_i[i]:
                f.write(f"{obj.literal}, ")
            f.write("}")
            f.write("\n")
def print_all(kb_pn, kb_i, kb_i_set):  # kb_i_set: can be kb_i_set or kb_i_name
    with open("KB.txt", "a") as f:
        sys.stdout = f # Change the standard output to the file we created.
        f.write("kb_pn: ")
        print(kb_pn)
        f.write("\n")
        sys.stdout = original_stdout # Reset the standard output to its original value
    print_kb_i(kb_i)
    with open("KB.txt", "a") as f:
        sys.stdout = f
        f.write("kb_i_name: ")
        print(kb_i_set)
        f.write("\n")
        sys.stdout = original_stdout

def empty_copy(obj):
    class Empty(obj.__class__):
        def __init__(self): pass
    newcopy = Empty(  )
    newcopy.__class__ = obj.__class__
    return newcopy

def is_negation(it):
    if "~" in it:
        return True
    return False

def extract(string, start='(', stop=')'):
    return string[string.index(start)+1:string.index(stop)]
    
class SingleLiteral():
    def __init__(self, literal, index):
        # initialized when created
        self.literal = literal  # eg.'Ready(x)'
        self.index = index
        self.predicate = literal
        self.argument = []
        self.var = set()

    def __copy__(self):
        newcopy = empty_copy(self)
        newcopy.literal = self.literal
        newcopy.index = self.index
        newcopy.predicate = self.predicate
        newcopy.argument = self.argument.copy()
        newcopy.var = self.var.copy()
        return newcopy

    def __str__(self):  # print(literal)
        return f'Literal symbol is {self.literal} with arguments {self.argument}, sentence index is {self.index}, var: {self.var}'
    
    def negation(self):
        """
        negate literal, update self.literal and return it, eg.p -> ~p, ~p -> p
        """
        if is_negation(self.literal):
            self.literal = self.literal.replace("~", "")
        else:
            self.literal = "~" + self.literal
        return self.literal
    
    def update_parameters(self):
        """
        split predicate and arguments from literal, update self.predicate, self.argument, self.is_unify,
        return updated predicate.
        """
        # update predicate
        if is_negation(self.predicate):
            self.predicate = self.literal.replace("~", "")
        self.predicate = self.predicate.split("(", 1)[0]
        # update argument
        self.argument = []  # initialize
        argu_str = extract(self.literal)
        if "," in argu_str:
            self.argument = argu_str.split(',')
        else:
            self.argument.append(argu_str)
        # update var set ()
        self.var = set()  # initialize
        for i in range(len(self.argument)):
            if not self.argument[i][0].isupper():
                self.var.add(self.argument[i][0])

    def update_kb_pn(self, kb_pn):
        """
        update this literal into kb_pn.
        """
        key = self.predicate
        if key not in kb_pn:
            kb_pn[key] = {"positive": set(), "negative": set()}
        if is_negation(self.literal):
            # kb_pn[key]["negative"].add((self.literal, self.index))
            kb_pn[key]["negative"].add(self.index)
        else:
            # kb_pn[key]["positive"].add((self.literal, self.index))
            kb_pn[key]["positive"].add(self.index)

    def update_kb_i(self, kb_i):
        """
        update this literal into kb_i.
        """
        key = self.index
        if self.index not in kb_i:
            kb_i[key] = set()
            # kb_i_name[key] = frozenset()
        kb_i[key].add(self)
        # kb_i_name[key].add(self.literal)

        # kb_i[key].add(self.literal)

    def update_kb_i_name(self, kb_i_name):
        """
        update this literal into kb_i_name.
        """
        key = self.index
        if self.index not in kb_i_name:
            kb_i_name[key] = set()
        kb_i_name[key].add(self.literal)
    
    def is_unified(self):
        if any(x.islower() for x in self.argument):
            return False
        return True
    

def load_background():
    """
    Load query and knowledge base from input text file into memory.
    """
    kb_pn = {}
    kb_i = {}
    kb_i_name = {}

    sentence = {}
    longSent = {}
    shortSent = {}
    longSent_cnf = {}

    with open(DIRECTORY, "r") as f:
        lines = f.readlines()

    # number of queries
    num["qnum"] = int(lines[0])
    
    # query space: {0: single literal, ...}: p or ~p
    for i in range(num["qnum"]):
        query[i] = lines[i + 1].rstrip()

    # number of sentences
    num["snum"] = int(lines[num["qnum"] + 1])

    # sentence space: {0: {"member": {set of all literals}, "conclusion": {}}, ...}
    for i in range(num["snum"]):
        it = {}
        it["premise"] = set(lines[i + num["qnum"] + 2].rstrip().split())
        it["conclusion"] = set()
        if len(it["premise"]) != 1:  # long sentence
            it["premise"].remove("=>")
            conclusion = lines[i + num["qnum"] + 2].rstrip().rsplit(" ", 1)[1]
            it["conclusion"].add(conclusion)
            it["premise"] -= it["conclusion"]  # get complement set
            if len(it["premise"]) != 1:
                it["premise"].remove("&")
            longSent[i] = it

            literal_c = SingleLiteral(conclusion, i+1)
            literal_c.update_parameters()
            literal_c.update_kb_pn(kb_pn)
            literal_c.update_kb_i(kb_i)
            literal_c.update_kb_i_name(kb_i_name)

            # longSent_def[i] = longSent[i]
            negate = set()
            for predicate in longSent[i]["premise"]:
                literal_l = SingleLiteral(predicate, i+1)
                predicate = literal_l.negation()  # apply inference def: p -> ~p, ~p -> p
                literal_l.update_parameters()
                literal_l.update_kb_pn(kb_pn)
                literal_l.update_kb_i(kb_i)
                literal_l.update_kb_i_name(kb_i_name)
                # print(literal_l)
                negate.add(predicate)
            # longSent_def[i]["member"] = negate

            cnf = set(negate.union(longSent[i]["conclusion"]))
            longSent_cnf[i] = cnf

            # kb_i_set.add(frozenset(cnf))

        else:  # short sentence
            shortSent[i] = set()
            ss = lines[i + num["qnum"] + 2].rstrip().split()[0]
            shortSent[i].add(ss)
            literal_s = SingleLiteral(ss, i+1)
            literal_s.update_parameters()
            literal_s.update_kb_pn(kb_pn)
            literal_s.update_kb_i(kb_i)
            literal_s.update_kb_i_name(kb_i_name)

            # kb_i_set.add(frozenset(shortSent[i]))

        sentence[i] = it

    return kb_pn, kb_i, kb_i_name

def resolution(kb_pn, kb_i, kb_i_set):  # kb = kb_pn, clauses = kb_i(contains query)
    resolved1 = set()
    resolved = set()  # index pair
    # record the already-true single literal
    # record1 = set()

    new = set()  # set of frozenset of clauses
    new_obj = set()
    while True:
        clauseNum = len(kb_i)
        if clauseNum >= LIMIT: 
            # print(">= LIMIT KB")
            return False
        addNum = clauseNum
        # choose clause1
        for i in range(clauseNum):
            for literal in kb_i[i]:
                predicate = literal.predicate  # using predicate find if opposites exist
                key = "positive" if is_negation(literal.literal) else "negative"
                # can be resolved
                ind = None
                for ind in kb_pn[predicate][key]:
                    # dont-resolve cases
                    if i < ind and (frozenset({i, ind}) not in resolved):
                        # with open("KB.txt", "a") as f:
                        #     sys.stdout = f
                        #     f.write(f"resolve [{i}] and [{ind}] for \"{predicate}\": ")
                        #     f.write("\n")
                        #     print_obj_clause(kb_i[i])
                        #     print("  &  ", end="")
                        #     print_obj_clause(kb_i[ind])
                        #     f.write("\n")
                            # sys.stdout = original_stdout
                        resolvedCl, resolvedObj = resolve(kb_i[i], kb_i[ind], literal, addNum)  # return a set of newclauses
                        if frozenset() in resolvedCl:  # if resolvents contains {} then return true
                            return True

                        for mem in resolvedCl:
                            if len(mem) == 1:
                                for osl in mem:
                                    if '~' in osl:
                                        if osl.replace('~', '') in record:
                                            return True
                                    elif '~'+osl in record:
                                        return True
                                    record.add(osl)

                        new.update(resolvedCl)
                        new_obj.update(resolvedObj)
                        addNum += len(resolvedCl)
                if ind != None: resolved1.add(frozenset({i, ind}))
            resolved.update(resolved1)
        if new.issubset(kb_i_set):
            # print("is subset")
            return False
        for obj in new_obj:
            for slo in obj:
                slo.update_kb_pn(kb_pn)
                slo.update_kb_i(kb_i)
        kb_i_set.update(new)


def unify(argu1, argu2):  # argu is string
    """
    for literal that can be unified, find substitute dictionary uni,
    return substitute dictionary and the clause number want to apply to.
    """
    uni = {}
    if argu1 == argu2:  # no need to unify, nothing changed
        return None, None
    elif argu1[0].islower() and argu2[0].isupper():
        uni[argu1] = argu2  # apply constant to variable
        return uni, "1"  # apply to 1
    elif argu2[0].islower() and argu1[0].isupper():
        uni[argu2] = argu1
        return uni, "2"
    elif argu2[0].islower() and argu1[0].islower():  # lower lower && not same
        uni[argu2] = argu1  # TODO: find which one is small, then apply
        return uni, "2"
    else:  # upper and upper and not same, couldn't unify
        print(argu1, argu2)
        raise NotImplementedError


def substitute(clause, unidict, key):
    """
    apply unidict for one argument(key) to the given clause.
    """
    for obj in clause:
        if key in obj.var:  # need to substitute
            for arg in obj.argument:
                if arg == key:
                    i = obj.argument.index(arg)
                    obj.argument[i] = unidict[key]  # 1. update this arg
            # 2. update literal
            jointed = ",".join(obj.argument)  # use "," to join each argu
            obj.literal = re.sub(r'\([^)]*\)', f'({jointed})', obj.literal)
            # 3. update all parameters
            obj.update_parameters()


def stantardize(clause1, clause2, literal1, literal2):
    """
    standardize the same variable in one clause before unification, 
    return clause1 and 2 after standardizing(change in place).
    also change and return literal1 which is in clause1, literal2 which is in clause2.
    """
    var1 = set()
    var2 = set()
    for obj in clause1:
        var1.update(obj.var)
    for obj in clause2:
        var2.update(obj.var)

    same = var1.intersection(var2)
    if (not (len(var1) == 0 or len(var2) == 0)) and len(same) != 0:  # have same variables
        if len(clause1) < len(clause2):
            flag = '1'
            clause = clause1  # change 1 based on 2, only when change 1 -> change literal
        else:
            flag = '2'
            clause = clause2  # change 2 based on 1
        chosen = alphabet - var1 - var2
        for v in same:  # for every variable
            new = chosen.pop()
            for obj in clause:
                if v in obj.var:
                    if obj.literal == literal1.literal and flag == '1':
                        literal1 = obj
                    elif obj.literal == literal2.literal and flag == '2':
                        literal2 = obj
                    # replace this var in obj.literal
                    for i in range(len(obj.argument)):
                        if obj.argument[i] == v:
                            obj.argument[i] = new
                    jointed = ",".join(obj.argument)  # use "," to join each argu
                    obj.literal = re.sub(r'\([^)]*\)', f'({jointed})', obj.literal)
                    obj.update_parameters()
    return literal1, literal2


def can_unify(literal1, literal2, l, a):
    """
    check whether literal1 can be resoved with literal2,
    if argument's number not equal, raise error.
    """
    if l != len(literal2.argument):
        raise NotImplementedError
    # check whether this literal(mem) can be resoved with literal_cp
    count = 0
    for i in range(l):
        if literal1.argument[i][0].isupper() and literal2.argument[i][0].isupper() \
            and literal1.argument[i] != literal2.argument[i]:
            return False
        # if all unify is lower->lower, continue
        elif literal1.argument[i][0].islower() and literal2.argument[i][0].islower():
            count += 1
    # TODO: this threshold
    if count == l and a > TOLERATE:
        return False
    return True


def resolve(clause1, clause2, literal, addNum):  # literal in clause1
    """
    for the given literal that can be resolved in clause1 and clause2, resolved all.
    deletes and unifies all resolvable opposites predicates(i.e A & ~A),
    returns a set of new resolved clauses.
    """
    a = len(clause1) + len(clause2)
    add_set = set()
    add_set_obj = set()
    can_re = set()
    for mem in clause2:
        if mem.predicate == literal.predicate:
            if is_negation(mem.literal) ^ is_negation(literal.literal):  # double check, they are negation
                # check whether this literal(mem) can be resoved with literal_cp
                l = len(mem.argument)
                ch = can_unify(mem, literal, l, a)
                if ch:
                    can_re.add(mem)
    
    while len(can_re) != 0:
        clause1_cp = set()  # clause: {literal_object, ...}
        clause2_cp = set()
        for i in clause1:
            clause1_cp.add(copy.copy(i))
        for i in clause2:
            clause2_cp.add(copy.copy(i))
        literal_cp = copy.copy(literal)

        mem = can_re.pop()
        # 1. standardize TODO: 
        literal_cp, mem = stantardize(clause1_cp, clause2_cp, literal_cp, mem)

        # 2. remove
        for slo in clause1_cp:
            if slo.literal == literal_cp.literal:
                # with open("KB.txt", "a") as f:
                #     f.write(f"delete [{slo2.literal}]")
                clause1_cp.remove(slo)
                break
        for slo2 in clause2_cp:
            if slo2.literal == mem.literal:
                # with open("KB.txt", "a") as f:
                #     f.write(f"delete [{slo2.literal}]")
                clause2_cp.remove(slo2)
                break

        # 3. unification & substitute
        # get unify dict, then substitute this argument
        uni_all = {}
        cant = False
        for i in range(l):
            unidict, apply = unify(literal_cp.argument[i], mem.argument[i])
            if unidict != None:
                key = next(iter(unidict))
                if key in uni_all:
                    if unidict[key] != uni_all[key]:
                        cant = True
                else:
                    uni_all[key] = unidict[key]

                if cant == False:
                    if apply == "1":  # apply to clause1
                        substitute(clause1_cp, unidict, literal_cp.argument[i])
                    else:  # apply to clause2
                        substitute(clause2_cp, unidict, mem.argument[i])
        
        if cant == True:
            continue

        # 4. merge two clause
        newClause = clause2_cp.union(clause1_cp)  # add not change, it's reference

        # 5. add to sets for return
        name = set()  # for every resolution, get a name set
        flag = False
        for obj in newClause:
            if addNum > SENTENCE_TRESHOLD:
                if not obj.is_unified():
                    flag = True
                    break
            if obj.literal in record:
                flag = True
                break
            obj.index = addNum
            name.add(obj.literal)
        # print(name)
        if not flag:
            add_set.add(frozenset(name))  # only set has .add
            add_set_obj.add(frozenset(newClause))
            # print(newClause)
            addNum += 1  # for every resolution, add one number

    # with open("KB.txt", "a") as f:
    #     sys.stdout = f
    #     f.write("add_set: ")
    #     print(add_set)
    #     print()
    #     sys.stdout = original_stdout
    
    return add_set, add_set_obj


def main():
    kb_pn, kb_i, kb_i_name = load_background()
    KB_PN = copy.deepcopy(kb_pn)
    KB_I = copy.deepcopy(kb_i)
    KB_I_NAME = copy.deepcopy(kb_i_name)

    # print_all(kb_pn, kb_i, kb_i_name)

    solutions = []
    for i in range(num["qnum"]):
        # update kb_i, kb_pn for this query
        literal_q = SingleLiteral(query[i], 0)  # 0 means it's query, not sentence
        literal_q.negation() # negate and add to kb_i, kb_pn
        literal_q.update_parameters()
        literal_q.update_kb_pn(kb_pn)
        literal_q.update_kb_i(kb_i)
        literal_q.update_kb_i_name(kb_i_name)

        # print_all(kb_pn, kb_i, kb_i_name)

        kb_i_set = set()
        for it in kb_i_name.values():
            it = frozenset(it)
            kb_i_set.add(it)
        
        # print(kb_i_set)
        # with open("KB.txt", "a") as f:
        #     sys.stdout = f
        #     f.write("kb_i_set: ")
        #     print(kb_i_set)
        #     f.write("\n")
        #     sys.stdout = original_stdout
        
        result = resolution(kb_pn, kb_i, kb_i_set)  # get answer
        if result:
            solutions.append("TRUE")
        else:
            solutions.append("FALSE")
        # print out solution of the current query
        kb_pn = copy.deepcopy(KB_PN)  # innitialize KB
        kb_i = copy.deepcopy(KB_I)
        kb_i_name = copy.deepcopy(KB_I_NAME)
        record.clear()
    
    solutions1 = enumerate(solutions, start=1)
    with open("output.txt", "w") as f:
        for i, solution in solutions1:
            f.write(solution)
            # avoid the new end line
            if i < len(solutions):
                f.write("\n")
   

if __name__ == "__main__":
    main()
