const ABOUT = "write a table as text to an IOBuffer, read it back with split and parse"
const EXPECT = "none: strings, substrings and vectors of substrings"
const SIZES = [:medium => ((10, 2), (2_000, 500))]

@borrowck function write_table(rows::Int, seed::Int)
    io = IOBuffer()
    for i in 1:rows
        println(io, i, ',', (i * seed) % 1000, ',', "name", i % 50, ',', i / 8)
    end
    return String(take!(io))
end

@borrowck function read_table(text::String)
    ids, amounts, names, values = Int[], Int[], String[], Float64[]
    for line in split(text, '\n')
        isempty(line) && continue
        fields = split(line, ',')
        push!(ids, parse(Int, fields[1]))
        push!(amounts, parse(Int, fields[2]))
        push!(names, String(fields[3]))
        push!(values, parse(Float64, fields[4]))
    end
    return sum(ids) + sum(amounts) + sum(values) + sum(length, names)
end

@borrowck function run(rows::Int, rounds::Int)
    total = 0.0
    for r in 1:rounds
        total += read_table(write_table(rows, r))
    end
    return total
end

function released(rows, rounds)
    total = 0.0
    for r in 1:rounds
        text = write_table(rows, r)
        ids, amounts, names, values = Int[], Int[], String[], Float64[]
        for line in split(text, '\n')
            isempty(line) && continue
            fields = split(line, ',')
            push_release!(ids, parse(Int, fields[1]))
            push_release!(amounts, parse(Int, fields[2]))
            push!(names, String(fields[3]))
            push_release!(values, parse(Float64, fields[4]))
        end
        total += sum(ids) + sum(amounts) + sum(values) + sum(length, names)
        release!(ids, amounts, values)
    end
    return total
end

function inplace(rows, rounds) # lazy splitting, no names, no columns
    total = 0.0
    io = IOBuffer()
    for r in 1:rounds
        truncate(io, 0)
        for i in 1:rows
            print(io, i); print(io, ','); print(io, (i * r) % 1000); print(io, ",name"); print(io, i % 50); print(io, ',')
            print(io, i / 8); print(io, '\n')
        end
        seekstart(io)
        text = read(io, String)
        ids, amounts, values, chars = 0, 0, 0.0, 0
        for line in eachsplit(text, '\n')
            isempty(line) && continue
            a = findnext(',', line, 1); b = findnext(',', line, a + 1); c = findnext(',', line, b + 1)
            ids += parse(Int, SubString(line, 1, a - 1))
            amounts += parse(Int, SubString(line, a + 1, b - 1))
            chars += c - b - 1
            values += parse(Float64, SubString(line, c + 1))
        end
        total += ids + amounts + values + chars
    end
    return total
end
